# 引擎架構

`mini-lean` 的核心是一個以 **normalization by evaluation (NbE)** 實作的
dependently typed kernel，外加一層表面語法的雙向elaborator。

```
原始碼 ──lexer──▶ token ──parser──▶ Command / Expr ──driver──▶ Elab ──▶ Term ──▶ Value
                                    (surface AST)         (core AST)      (semantics)
```

## 模組

| 檔案 | 職責 |
| --- | --- |
| `src/lexer.rs` | 手寫掃描器：識別字（支援 `a.b` 命名空間）、數字、註解（`--` 行、`/- -/` 區塊）、關鍵字、Unicode 箭頭 |
| `src/parser.rs` | 遞迴下降 + Pratt 解析：命令、項、綁定群組、`forall`、tactic |
| `src/ast.rs` | 表面語法：`Expr`、`Command`、`Binder`、`Tactic` |
| `src/core.rs` | 核心項 `Term`、語意值 `Value`、環境 `Env`、`Global`、conversion、NbE、內建 prelude |
| `src/elab.rs` | 雙向elaborator：定型、`by` tactic 的執行、`structure` 的程式碼生成 |
| `src/pretty.rs` | 語意值的 pretty printer |
| `src/prelude.lean` | 用 mini-lean 語法寫的邏輯庫，每個檔案執行前載入 |
| `src/lib.rs` | `Driver`：命令執行、section 變數管理、`run_source` / `run_file` |
| `src/main.rs` | CLI |

## 核心項與語意值

核心項（`core::Term`）是 de Bruijn 索引的簡單樹：

```text
Sort(l) | Var(i) | Pi(a, b) | Lam(b) | App(f, x) | Let(v, b) | Const(id) | Lit(n)
```

語意值（`core::Value`）：

```text
Sort(l) | Pi(dom, closure) | Lam(closure) | Nat(n) | Neutral(...)
```

* `Env` 是 persistent 的鏈式環境（`Rc` 節點），`Env::get(i)` 取 de Bruijn 索引
  `i` 對應的值。
* `Neutral` 是 `Var(level)`、`App(neutral, value)`、`Const(id, args)` 三種中性
  形式，用來表示無法展開的項（例如公理、含有自由變數的項）。
* `Value::Induct(id, params)` 是套用了參數的歸納型別；`Value::Ctor(id, index,
  args)` 是套用完整的建構子。
* `Value::QuotType(α, r)` 是商型別；`Value::QuotMk(α, r, a)` 是代表元。
* `Global` 是常數表：`ConstDef { name, ty, kind, arity, auto_vars }`。
  `kind` 分為 `Def(body)`、`Axiom`、`Builtin(op)`、`Inductive(data)`、
  `Constructor(data, index)`、`Recursor(data, level)`。
* `Term::Pi` / `Value::Pi` 帶一個「隱含繫結」旗標；`Term::Meta` / `Value::Meta`
  是 elaboration 時期的 metavariable（進入環境前必須被 zonk 掉）。

## Metavariable 與 unification

Elaborator 維護一張 metavariable 表（`Elab::metas`）。conversion 在比較時若
遇到 meta，就把它**指派**成另一側（先做 occurs check 防止循環）。宣告完成後
以 `zonk` 把已解的 meta 代換掉（解在更深的繫結下要重新編號），未解的 meta
是錯誤。最後 `check_core_term` 在 **term 層級**重新型別檢查每個宣告的型別與
主體，確保任何（包含由 unification 產生的）項都不會帶著型別錯誤進入環境。

隱含參數就是靠這套機制：應用位置遇到隱含 Pi 時插入 meta（`insert_implicits`），
再由實際引數的型別或預期型別求解。

## 定義相等（conversion）

`core::conv` 比較兩個語意值：

* `Sort`、`Nat` 直接比較；
* `Pi`/`Lam` 先比 domain，再以**同一個** fresh 變數（`ConvCtx::next` 保證
  兩側使用同一 level）比較 body；
* 中性值逐一比較（`Const` 要常數 id 相同且引數逐一相等）。

變數在語意值中以 **level**（由外往內計數）表示，quotation 時再轉回
de Bruijn 索引；pretty printer 也依 level 命名，因此 `max_free_level` 會先算出
最大自由 level，讓新綁定取到不會撞名的 level。

## NbE

* **評估** `eval(g, env, term)`：把項求值成值。`Const` 依 `kind` 展開
  （`Def` 展開 body、`Builtin` 做內建運算、`Axiom` 保持中性）。
* **quotation** `quote(g, depth, value)`：把值寫回項；遇到 `Pi`/`Lam` 會引入
  一個 `Var(depth)` 作為 fresh 變數。
* 定義相等就是「quotation 後結構相等」，或直接用 `conv` 在值上比較。

`core::quote_abstract` 是 `rw` 的關鍵：它在 quotation 的同時，把所有與目標
**定義相等**的子值換成一個新變數，得到 motive `λ x, …`。

## 歸納型別與 recursor

`inductive` 宣告會在 kernel 中加入三種常數：

* 型別本體 `Name`：類型為 `(params) → Type`，求值後是 `Value::Induct`；
* 建構子 `Name.ctor`：類型為 `(params) → (args) → Name params`，套用完所有
  引數後求值為 `Value::Ctor`；
* recursor `Name.rec` / `Name.recType`：motive 分別進入 `Prop` 與 `Type`。

recursor 的引數配置是「參數 → motive → 各建構子的分支 → 被消去項」。套用到
建構子 `c a₁ … aₙ` 時，`core::reduce_recursor` 會：

1. 取出對應建構子的分支 `br`；
2. 若建構子有遞迴引數（位於 `a_k`），先遞迴呼叫 recursor 得到歸納假設
   `m a_k`；
3. 回傳 `br a₁ … aₙ ih`。

因此 recursor 的計算是**定義化**的，`List.recType … (List.cons a l)` 會直接
歸約成分支的結果。

商型別的計算由 kernel 提供（`ConstKind::QuotType / QuotMk / QuotLift /
QuotInd`）：`Quot α r` 與 `Quot.mk α r a` 歸約成 canonical 值；
`Quot.lift … (Quot.mk … a)` 與 `Quot.ind … (Quot.mk … a)` 歸約成函數作用在
`a` 上。四個常數在 prelude 以公理形式宣告型別，`Global::install_quot` 再把
kind 換成 kernel 版本；`Quot.sound` 維持公理。

## `match` 的編譯

`elab::check_match` 把模式匹配編譯成 recursor 的應用：

* motive 是常數 motive `fun _ => T`（`T` 為宣告的結果型別）；
* 每個分支是 `fun 引數… ih => 主體`，其中 `ih` 的型別也是 `T`；
* 分支必須依建構子順序排列，且涵蓋所有建構子。

motive 所在的宇宙（`Prop` 或 `Type`）由 `Elab::universe` 追蹤：在
`elab_definition` / `elab_theorem` 中由宣告型別的型別決定。

## 內建 prelude（`core::Global::new`）

`Nat`、`Bool`、`Bool.true/false`、`Eq`、`Eq.refl`、`Eq.symm`、`Eq.trans`、
`Eq.rec`，以及 `Nat.add/mul/sub/div/pow/succ/beq`（`Builtin` 型態，會實際
計算）。另外 `src/prelude.lean` 用 mini-lean 語法定義了邏輯庫，以及 `List`
與 `Option` 兩個歸納型別。`Eq.rec` 的型別為

```text
Eq.rec : (α : Type) → (m : α → Prop) → (a b : α) → m a → Eq α a b → m b
```

`rw` 的證明 term 就是用 `Eq.rec` 從 `m` 在左端的證明搬到右端。

## Elaborator

`elab::Elab` 保存一個 `ctx: Vec<Binding>`（名字、型別、可選的值）與一個
`Global` 的借用。核心操作：

| 方法 | 說明 |
| --- | --- |
| `infer(e)` | 推出 `(term, type)`；`App` 需 domain 型別的子項，`check` 之 |
| `check(e, expected)` | 以預期型別定型 |
| `infer_pi` / `infer_lam` | 依序推入綁定；`Prop` 的 Pi 保持 `Prop` |
| `instantiate_constant` | 依 `auto_vars` 依名稱自動套用 section 變數 |
| `check_tactics` | 執行 tactic 序列（`rfl` / `exact` / `assumption` / `rw` / `symm`） |
| `resolve_projection` | 點記法 `x.field` |

`rw` 的實作步驟：

1. 推斷規則 `h` 的型別，拆成 `Eq α lhs rhs`；
2. 以 `quote_abstract` 在目標值中抽象出所有等於 `lhs`（反向則 `rhs`）的子項，
   得到 motive；
3. 目標換成 `motive rhs`；
4. 以 `Eq.rec`（反向時先用 `Eq.symm`）把後續證明搬到新目標。

## `structure` 的程式碼生成

`elab::elab_structure` 產生：

* 型別常數 `Name`：`(params) → Type`；
* 建構子 `Name.mk`：`(params) → fields → Name params`；
* 投影 `Name.field`：`(params) → Name params → field_type`；
* 計算公理 `Name.field_mk`：`Eq field_type (Name.field … (Name.mk …)) field`；
* eta 公理 `Name.eta`：`Eq (Name params) (Name.mk params (proj … r) …) r`。

型別建構用 `core::shift` 把欄位網域在先前欄位之下位移；投影結果型別以
「在參數環境中求值、再多 quote 一層」取得。

## Section 變數

`Driver` 維護 `scopes: Vec<Vec<Binder>>`。每個區段變數宣告：

* 宣告時，所有區段變數被加成該常數的**前置 Pi 參數**（因此常數離開區段後
  依然型別正確）；
* 使用時，`instantiate_constant` 依 `auto_vars`（區段變數名稱）逐一嘗試套用
  當前上下文中的同名變數，型別需定義相等。

## 效能特性

* 環境與項都用 `Rc` 共用，避免複製；
* 公理保持中性值，不會被反覆展開；
* 內建 Nat 運算在 `Builtin` 中直接計算，不經過 term 展開。
