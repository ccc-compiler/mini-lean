# 已知限制與後續工作

本文件列出 `mini-lean` 目前**沒有**實作的東西，以及若要把它推成真正的
mathlib 級系統，需要依序補上什麼。

## 目前的限制

### 型別系統

| 缺什麼 | 影響 |
| --- | --- |
| `Nat` 的 recursor | `Nat`/`Bool` 是內建常數（字面值會實際計算），因此無法對 Nat 做歸納證明 |
| 宇宙多態 | recursor 分成 `Name.rec`（`Prop`）與 `Name.recType`（`Type`）兩個，而不是單一多態的 `Name.rec` |
| 隱含參數 / 推論變數 | 每個引理都要手寫所有參數；`Pair.fst α β p` 這類呼叫冗長 |
| typeclass / instance 搜尋 | 代數階層（group / ring / field）無法模組化；只能用 `section` 變數硬寫 |
| quotient type | 無法用商建構 `Int`、`Rat`、`Real`（Cauchy 序列取商）、多項式環 |
| 宇宙多態 | 只能用固定 `Type` / `Type n` |
| `Prop` 上的 proof irrelevance、function extensionality、quotient soundness | 只能以公理形式另外宣告 |
| heterogeneous equality（`HEq`） | 只能處理同型等式 |

### 邏輯與 tactic

| 缺什麼 | 影響 |
| --- | --- |
| `apply` / `have` / `calc` / `induction` / `cases` / `simp` | 證明只能靠 `exact`、`rw`、`rfl`、`assumption` 拼出來 |
| `ring` / `linarith` / `field_simp` / `norm_num` | 多項式與不等式正規化要手寫 |
| `contradiction` / `by_contra` | 反證要手寫 `classical` 與 `Not` |

### 語法

* 沒有版面（layout）語意：命令以行末或關鍵字結尾，縮排不影響解析。
* `let` 必須寫成 `let x := e; body`。
* `structure` 的欄位以 `{ … }` 括住並用逗號分隔。
* `+ - * / ^` 固定為 `Nat` 運算，沒有 overloaded notation。

### 分析

* `Real`、`Complex`、`deriv`、`integral` 皆是公理，沒有從零建構的實數／複數。
* 沒有極限、連續、緊緻性、測度論。

## 後續工作（建議順序）

1. ~~**歸納型別 + recursor**~~ ✅ 已完成
   kernel 已支援 `Value::Induct` / `Value::Ctor` 與 `Inductive` / `Constructor` /
   `Recursor` 三種常數種類；`inductive` 指令會產生**可定義化計算**的 recursor
   （`Name.rec` 進入 `Prop`、`Name.recType` 進入 `Type`）；`structure` 已改為
   「單建構子的歸納型別」，因此投影是定義（`rfl` 可證），且支援依賴欄位；
   `match` 會編譯成 recursor 應用。
   尚未完成：陽性檢查、索引歸納型別、依賴比對、`Nat` 的 recursor。
2. **隱含參數 + typeclass** — 隱含參數 ✅ 已完成；typeclass 尚未實作
   已完成：`Term::Pi` / `Value::Pi` 帶隱含旗標；elaborator 有 metavariable 表
   與 unification（conv 時指派、occurs check、zonk）；隱含參數在應用位置自動
   插入並求解；`_` 洞；`apply` tactic；term 層級的型別檢查器
   （`check_core_term`）確保任何宣告進入環境前都通過 kernel 檢查。
   尚未完成：typeclass / instance 搜尋（需要 instance 登錄表 + 依目標型別
   搜尋與 backtracking）、命名參數（`(α := T)`）、`rw` 對隱含參數引理的
   高階匹配。
3. **quotient type** ✅ 已完成
   kernel 內建 `Quot` / `Quot.mk` / `Quot.lift` / `Quot.ind`（定義化歸約）與
   `Quot.sound` 公理；`examples/quotient.lean` 用它建構了整數（自然數對的
   商）並以 `Quot.lift` 定義了可計算的 negation。
   尚未完成：用 quotient 實際建構 `Int` / `Rat` 的完整函式庫（運算與律）。
4. **戰術擴充**：`apply` ✅、`have` ✅、`induction` / `cases` ✅（編譯成
   recursor，含歸納假設）；尚缺：`calc`、`simp`、`ring`、`linarith`。
5. **從零建構分析**：極限與連續、`Real` 的完备性、導數、Riemann 積分，然後
   `examples/ftc.lean` 中的 `FTC_part1` 與 `deriv_sub_eq_zero_constant` 就能
   從公理降級為定理。
   前提：`Real` 需要 quotient（建構 Cauchy 序列的商）與完备性公理。
6. **從零建構複分析**：整函數、Cauchy 積分定理、Liouville 定理，然後
   `examples/fta.lean` 中的 `liouville` 與 `poly_inv_*` 也能降級為定理。
7. **效能**：快取正規化結果、`opaque` 宣告、heartbeat 限制、平行化。

## 目前的「誠實聲明」

在 `examples/ftc.lean` 與 `examples/fta.lean` 中，被假設的部分正是分析裡最
困難的部分。要把這兩個檔案升級為「從公理基礎推出」，需要第 5、6 步的工作；
在那之前，這兩個檔案示範的是**推理結構**（proof architecture）而不是
從零建構的分析學。
