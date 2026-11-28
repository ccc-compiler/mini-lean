# 語言參考

本文件描述 `mini-lean` 目前支援的語法。所有程式碼片段都是可直接執行的完整
程式（`cargo run -- <file>`）。

## 1. 命令

| 命令 | 說明 |
| --- | --- |
| `def name binders [: type] := term` | 定義（可遞迴受限，見限制） |
| `theorem name binders : type := term` | 定理，會檢查證明 |
| `example binders : type := term` | 匿名定理，只檢查不加入環境 |
| `axiom name binders : type` | 公理（只宣告型別） |
| `section [name]` … `end [name]` | 區段；區段內的變數會自動成為參數 |
| `variable binders` | 在目前區段加入變數 |
| `structure name binders where { field : type, … }` | 記錄型別（單建構子的歸納型別） |
| `inductive name binders where { ctor : type, … }` | 歸納型別 |
| `#check term` | 印出推導出的型別 |
| `#eval term` | 印出正規化後的值 |

綁定寫法：

```lean
def id (α : Type) (x : α) : α := x
def compose (α β γ : Type) (f : β → γ) (g : α → β) (x : α) : γ := f (g x)
```

`{ … }` 與 `[ … ]` 括號的綁定目前只被解析、行為與 `( … )` 相同（隱含參數與
推論尚未實作）。

## 2. 項

```lean
-- 文字
def f (α : Type) (x : α) : α := x
-- 數字（Nat）
def five : Nat := 5
-- 宇宙
def u : Type := Nat
def p : Prop := True
def u1 : Type 2 := Type 1
-- 函數型別
def f1 (α : Type) : α → α := fun x => x
def f2 (α : Type) (x : α) : α := x
-- 相依函數型別
axiom default_of (α : Type) (β : α → Type) (a : α) : β a
def f3 (α : Type) (β : α → Type) (a : α) : β a := default_of α β a
```

可用的項建構子：

| 形式 | 說明 |
| --- | --- |
| `x` | 變數／常數 |
| `n` | Nat 字面值 |
| `Prop`、`Type`、`Type n` | 宇宙 |
| `f a b` | 套用 |
| `fun x => e`、`fun (x : A) => e`、`fun x : A => e` | lambda |
| `A → B`、`∀ x : A, B`、`∀ x : A, B` | Pi 型別（`→` 與 `⇒`、`∀` 皆可） |
| `a = b` | 同型等式 |
| `a + b`、`a - b`、`a * b`、`a / b`、`a ^ b` | Nat 運算（見限制） |
| `let x := e; body`、`let x : T := e; body` | 區域綁定 |
| `by t1; t2; …` | tactic 區塊 |
| `match e with \| ctor x … => body` | 模式匹配（編譯成 recursor） |
| `_` | 洞：一個待解的 metavariable，由 unification 求解 |

Pi 型別可寫成前綴式或箭頭式：

```lean
def pi1 : (x : Nat) → Nat := fun x => x
def pi2 : ∀ x : Nat, Nat := fun x => x
def pi3 : ∀ x : Nat, Nat → Nat := fun x y => x
```

`Prop` 是非偏隱含的（impredicative）：目標是 `Prop` 的 Pi 仍然是 `Prop`。

```lean
def and_like (p q : Prop) : Prop := (r : Prop) → (p → q → r) → r
def also_like (p : Prop) : Prop := (r : Prop) → (p → r) → r
```

## 3. 等式與 tactic

等式是內建的 `Eq`：

```lean
axiom h : 1 = 1
example : 1 = 1 := rfl
example : 1 = 1 := h
```

prelude 另有 `Eq.symm`、`Eq.trans`、`Eq.rec`。

可用 tactic（以 `;` 串接）：

| tactic | 說明 |
| --- | --- |
| `rfl` | 以定義相等關閉目標（目標須為等式） |
| `exact e` | 以 `e` 關閉目標 |
| `assumption` | 以上下文中的假設關閉目標 |
| `rw [h]` | 以 `h` 重寫目標；`rw [h1, h2]` 依序重寫 |
| `rw [← h]` | 反向重寫（以 `h` 的右端換成左端） |
| `symm` | 把目標等式左右互換，再交給後續 tactic |
| `apply e` | 以洞填入 `e` 的顯式參數，把結論與目標統一（`apply` 必須關閉目標） |
| `have h : T := proof` | 在上下文中加入一個區域證明，繼續後續 tactic |
| `induction x with \| ctor b… ih => t …` | 結構歸納：編譯成 recursor，每個建構子一個分支 |
| `cases x with …` | 同 `induction`（語法別名，分支命名強調意圖） |

`rw` 會把目標中**所有**與被重寫項定義相等（conversion）的子項換掉，並用
`Eq.rec`（反向時用 `Eq.symm`）搬運證明。若 `rw` 之後沒有其他 tactic，且剩下
的目標可由 `rfl` 關閉，就會自動關閉。

```lean
axiom f : Nat → Nat
axiom h : f 0 = 1
example : f 0 = 1 := by rw [h]
example : 1 = f 0 := by rw [← h]
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by rw [h1, h2]
example (a b : Nat) (h : a = b) : b = a := by symm; exact h

-- apply：以洞填入引數，結論與目標統一
axiom add_zero_ax (n : Nat) : n + 0 = n
example (m : Nat) : m + 0 = m := by apply add_zero_ax

-- have：先存一個區域證明
example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a := by
  have h3 : a = b := h1;
  exact Eq.trans _ _ _ _ h3 h2
```

`rw` 找不到被重寫項時會報錯：

```lean
axiom f : Nat → Nat
axiom h : f 0 = 1
-- expect-error: 目標裡沒有 f 0
example : f 1 = 1 := by rw [h]
```

（上面這段預期會報錯：`rw failed: did not find `f 0` in the goal`。）

## 4. `section` / `variable`

區段內宣告的**每一個**常數（`def` / `theorem` / `axiom` / `structure`）都會把
區段變數當成額外的前置參數；而在區段內使用這些常數時，會依**名稱**自動套用
目前上下文中的同名變數（型別需一致）。

```lean
section Group
variable (G : Type)
variable (mul : G → G → G)
variable (one : G)
variable (inv : G → G)
variable (one_mul : (a : G) → mul one a = a)

theorem use_one_mul (a : G) : mul one a = a := one_mul a
end Group
```

`use_one_mul` 的實際型別是 `(G) (mul) (one) (inv) (one_mul) → (a : G) → …`，
因此離開區段後仍可安全使用。

## 5. `inductive`

`inductive` 宣告歸納型別，並自動產生**可定義化計算的 recursor**：

```lean
inductive Colour where {
  red : Colour,
  green : Colour,
  blue : Colour
}
```

產生的常數：

| 名稱 | 型別 |
| --- | --- |
| `Colour` | `Type` |
| `Colour.red` / `.green` / `.blue` | 建構子 |
| `Colour.rec` | motive 進入 `Prop` 的 recursor |
| `Colour.recType` | motive 進入 `Type` 的 recursor |

`Colour.rec` 的型別如下（三個建構子各一個分支）：

```
Colour.rec : (motive : Colour → Prop) →
  motive Colour.red → motive Colour.green → motive Colour.blue →
  (c : Colour) → motive c
```

recursor 套用到建構子時會**定義化地**歸約，因此可以直接用它定義遞迴函式：

```lean
inductive Colour where {
  red : Colour,
  green : Colour,
  blue : Colour
}
def flip (c : Colour) : Colour :=
  Colour.recType (fun _ => Colour) Colour.green Colour.red Colour.blue c

#eval flip Colour.red
```

`Prop` 版本的 recursor 可用來做歸納證明：

```lean
inductive Colour where {
  red : Colour,
  green : Colour,
  blue : Colour
}
theorem colour_cases (c : Colour) :
    Or (Eq Colour c Colour.red)
       (Or (Eq Colour c Colour.green) (Eq Colour c Colour.blue)) :=
  Colour.rec
    (fun c => Or (Eq Colour c Colour.red)
       (Or (Eq Colour c Colour.green) (Eq Colour c Colour.blue)))
    (Or.inl (Eq Colour Colour.red Colour.red)
      (Or (Eq Colour Colour.red Colour.green) (Eq Colour Colour.red Colour.blue))
      (Eq.refl Colour Colour.red))
    (Or.inr (Eq Colour Colour.green Colour.red)
      (Or (Eq Colour Colour.green Colour.green) (Eq Colour Colour.green Colour.blue))
      (Or.inl (Eq Colour Colour.green Colour.green)
        (Eq Colour Colour.green Colour.blue)
        (Eq.refl Colour Colour.green)))
    (Or.inr (Eq Colour Colour.blue Colour.red)
      (Or (Eq Colour Colour.blue Colour.green) (Eq Colour Colour.blue Colour.blue))
      (Or.inr (Eq Colour Colour.blue Colour.green)
        (Eq Colour Colour.blue Colour.blue)
        (Eq.refl Colour Colour.blue)))
    c
```

建構子可以帶一個**遞迴引數**（型別為 `Name params`），recursor 便會多出歸納假設：

```lean
inductive Stack (α : Type) where {
  empty : Stack α,
  push : α → Stack α → Stack α
}

def size (α : Type) (s : Stack α) : Nat :=
  Stack.recType α (fun _ => Nat) 0 (fun a s ih => Nat.succ ih) s

#eval size Nat (Stack.push Nat 1 (Stack.push Nat 2 (Stack.empty Nat)))
```

（`ih` 就是歸納假設，`motive s`。）

## 6. `structure`

`structure` 是「單建構子的歸納型別」，因此投影是**定義**（可由 `rfl` 檢查），
欄位也可以依賴先前的欄位：

```lean
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}
```

會產生：

| 名稱 | 型別 |
| --- | --- |
| `Pair` | `(α β : Type) → Type` |
| `Pair.mk` | `(α β : Type) → α → β → Pair α β` |
| `Pair.fst` | `(α β : Type) → Pair α β → α` |
| `Pair.snd` | `(α β : Type) → Pair α β → β` |
| `Pair.fst_mk` | `… → Eq α (Pair.fst α β (Pair.mk α β a b)) a` |
| `Pair.snd_mk` | `… → Eq β (Pair.snd α β (Pair.mk α β a b)) b` |
| `Pair.eta` | `… → Eq (Pair α β) (Pair.mk α β (Pair.fst α β p) (Pair.snd α β p)) p` |

投影以 recursor 定義，所以計算律是定義性的：

```lean
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}
example (α β : Type) (a : α) (b : β) :
    Eq α (Pair.fst α β (Pair.mk α β a b)) a := rfl
```

依賴欄位也可用：

```lean
structure Sigma (α : Type) (β : α → Type) where {
  fst : α,
  snd : β fst
}
example (α : Type) (β : α → Type) (a : α) (b : β a) :
    Eq (β a) (Sigma.snd α β (Sigma.mk α β a b)) b := rfl
```

另外支援點記法 `p.fst`（等價於 `Pair.fst α β p`，參數由 `p` 的型別推得）：

```lean
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}
example (α β : Type) (p : Pair α β) : Eq α (p.fst) (Pair.fst α β p) :=
  Eq.refl α (Pair.fst α β p)
```

`structure` 放在 `section` 裡時，區段變數同樣會成為前置參數並自動套用：

```lean
section M
variable (M : Type)
variable (op : M → M → M)
structure Monoid where {
  op_assoc : (a b c : M) → op (op a b) c = op a (op b c)
}
end M
```

限制：欄位可依賴參數、區段變數與先前欄位；`eta` 仍以公理形式給出（它無法由
`rfl` 得到）。

### `induction` / `cases`

`induction x with | ctor binders => tactics ...` 把目標中出現的 `x` 抽象成
motive，編譯成該型別的 recursor；每個建構子一個分支，分支中可使用建構子的
引數，遞迴建構子還會多一個歸納假設 `ih`（即 motive 作用在遞迴引數上）：

```lean
inductive Nat2 where {
  zero : Nat2,
  succ : Nat2 → Nat2
}
theorem pred_or (n : Nat2) :
    Or (Eq Nat2 n Nat2.zero)
       (Exists Nat2 (fun m => Eq Nat2 n (Nat2.succ m))) := by
  induction n with
  | zero =>
    exact Or.inl (Eq Nat2 Nat2.zero Nat2.zero)
      (Exists Nat2 (fun m => Eq Nat2 Nat2.zero (Nat2.succ m)))
      (Eq.refl Nat2 Nat2.zero)
  | succ m ih =>
    exact Or.inr (Eq Nat2 (Nat2.succ m) Nat2.zero)
      (Exists Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)))
      (Exists.intro Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)) m
        (Eq.refl Nat2 (Nat2.succ m)))
```

注意：分支中的命題必須以該建構子**實例化**（`n` 已被 motive 抽象掉）；每個
建構子都要有分支，分支的名稱數量要符合「建構子引數 + 歸納假設」。

## 7. `match`（模式匹配）

`match` 會被編譯成該歸納型別的 recursor（motive 為常數 motive `fun _ => T`），
所以每個分支都必須產生同樣的型別 `T`，而且必須涵蓋所有建構子。若建構子有
遞迴引數，其分支會額外多一個歸納假設 `ih`：

```lean
def head (α : Type) (l : List α) : Option α :=
  match l with
  | List.nil => Option.none α
  | List.cons a t => Option.some α a

#eval head Nat (List.cons Nat 7 (List.nil Nat))
```

注意 `match` 只能用在有預期型別的位置（`def` / `theorem` 的宣告型別、
`example` 的型別），因為 motive 需要知道結果型別所在的宇宙。

`match` 的結果是**可定義化計算**的： scrutinee 是建構子時，整個匹配會歸約成
對應分支的值。

## 8. 隱含參數與洞

宣告可以用 `{…}` 宣告**隱含參數**；使用時會自動插入 metavariable，並由
unification（實際引數的型別或整個項的預期型別）求解：

```lean
def id2 {α : Type} (x : α) : α := x
#eval id2 5
example : id2 5 = 5 := rfl

def applyNat (f : Nat → Nat) (n : Nat) : Nat := f n
#eval applyNat id2 3
```

注意事項：

* 隱含參數**無法**用位置方式補上（沒有命名參語法）；它們只能靠 unification 求解。
* `rw` 的規則必須是完全套用的等式；一條左端還是 metavariable 的規則會把整個
  目標吞掉，因此不支援。
* `Eq` 的型別參數必須落在 `Type`（引擎沒有宇宙多態），所以不能直接對兩個
  **證明**（Prop 的元素）寫 `Eq`。

洞 `_` 是顯式的 metavariable，型別就是預期型別：

```lean
example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a :=
  Eq.trans _ _ _ _ h1 h2
example (p q : Prop) (h : And p q) : p := And.left _ _ h
```

解不開的洞是錯誤（`cannot infer implicit argument`）：

```lean
def bad : Nat := _
-- expect-error: 無法推導這個洞
```

## 9. Prelude

每個檔案在解析前會先載入 `src/prelude.lean`，其中用 Church 編碼定義了：

| 名稱 | 型別 |
| --- | --- |
| `False` | `Prop`（定義為 `(p : Prop) → p`） |
| `True` | `Prop`（定義為 `(p : Prop) → p → p`） |
| `Not p` | `p → False` |
| `And p q` | `(r : Prop) → (p → q → r) → r` |
| `Or p q` | `(r : Prop) → (p → r) → (q → r) → r` |
| `Exists α p` | `(r : Prop) → ((x : α) → p x → r) → r` |
| `Iff p q` | `And (p → q) (q → p)` |
| `Ne α a b` | `Not (Eq α a b)` |
| `classical` | 公理：`(p : Prop) → Not (Not p) → p` |
| `List`、`Option` | prelude 中的歸納型別（含 recursor） |
| `Quot`、`Quot.mk`、`Quot.lift`、`Quot.ind` | 商型別（kernel 內建計算） |
| `Quot.sound` | 公理：`r a b → Eq (Quot α r) (Quot.mk α r a) (Quot.mk α r b)` |

並提供引理：`False.elim`、`Not.elim`、`And.intro/left/right/elim`、
`Or.inl/inr/elim`、`Exists.intro/elim`、`Iff.intro/mp/mpr`、`byContradiction`。

```lean
example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq
example (p : Prop) (hp : p) : Or p p := Or.inl p p hp
example : Exists Nat (fun n => n = 0) :=
  Exists.intro Nat (fun n => n = 0) 0 (Eq.refl Nat 0)
example (p : Prop) (h : Not (Not p)) : p := byContradiction p h
```

## 10. 內建型別與運算

| 名稱 | 說明 |
| --- | --- |
| `Nat` | 自然數，支援字面值 |
| `Bool`、`Bool.true`、`Bool.false` | 布林 |
| `Nat.add` / `+` | Nat 加法 |
| `Nat.mul` / `*` | Nat 乘法 |
| `Nat.sub` / `-` | Nat 減法（截斷於 0） |
| `Nat.div` / `/` | Nat 整除（除以 0 得 0） |
| `Nat.pow` / `^` | Nat 冪 |
| `Nat.succ`、`Nat.beq` | 後繼與相等判定 |

`+ - * / ^` 一律是 **Nat** 運算；其他型別的運算要用自己宣告的函式
（例如 `Real.add`）。

```lean
#eval 2 ^ 10
#eval 7 - 9
#eval Nat.beq 3 3
```

## 11. 限制

- `Nat` 與 `Bool` 是內建的常數（`Nat` 沒有 recursor，因此無法對 Nat 做歸納）；
  其他歸納型別可用 `inductive` 宣告。
- 有隱含參數（`{x : T}`），但沒有 typeclass、instance 搜尋與命名參數；
  隱含參數只能靠 unification 求解。
- 有商型別（`Quot` + `Quot.sound` 公理）；沒有 proof irrelevance、function
  extensionality；`classical` 與 `Quot.sound` 是 prelude 中僅有的兩個邏輯公理。
- 沒有遞迴定義（宣告時名字尚未進入環境）。
- `let` 使用 `let x := e; body` 形式（分號，不是排版）。
- 程式碼區塊沒有版面縮排語意，行末即為命令邊界。
