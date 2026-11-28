# 教學

從最小例子開始，逐步用到本引擎支援的全部功能。每段程式碼都可直接執行。

## 1. 定義與 `#eval`

```lean
def double (n : Nat) : Nat := n + n
def square (n : Nat) : Nat := n * n
#eval double 21
#eval square 7
#check double
```

`#eval` 會把項正規化後印出；`#check` 印出推導出的型別。

## 2. 定義相等與 `rfl`

```lean
def double (n : Nat) : Nat := n + n
example : double 3 = 6 := rfl
example (n : Nat) : n = n := rfl
example : 1 + 1 = 2 := rfl
```

`rfl` 只在兩端**定義相等**時成立；`example : 1 + 1 = 3 := rfl` 會失敗。

## 3. 命題與證明 term

命題就是 `Prop` 裡的型別，證明就是函數：

```lean
def modus_ponens (p q : Prop) (hp : p) (h : p → q) : q := h hp
example (p q : Prop) (hp : p) (h : p → q) : q := h hp
example (p : Prop) (hp : p) : p := by assumption
example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp
```

## 4. `let` 與局部展開

```lean
example : (let x := 5; x + x) = 10 := rfl
def twice (n : Nat) : Nat :=
  let m := n + n;
  m + m
example : twice 3 = 12 := rfl
```

## 5. 重寫 `rw`

等式可以當作重寫規則使用：

```lean
axiom f : Nat → Nat
axiom h : f 0 = 1
example : f 0 = 1 := by rw [h]
example : 1 = f 0 := by rw [← h]
```

多個規則會依序套用，且會套用到目標中**所有**可重寫的位置：

```lean
example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by rw [h1, h2]
```

`symm` 可反轉目標：

```lean
example (a b : Nat) (h : a = b) : b = a := by symm; exact h
```

## 6. 邏輯（prelude）

prelude 提供 Church 編碼的 `And` / `Or` / `Not` / `Exists` / `Iff`：

```lean
example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq
example (p q : Prop) (hp : p) : Or p q := Or.inl p q hp
example (p q : Prop) (hp : p) : Or q p := Or.inr q p hp
example (p : Prop) (h : Not (Not p)) : p := byContradiction p h
example (p q : Prop) (h : Iff p q) : p → q := Iff.mp p q h
```

`Exists` 的用法：

```lean
example : Exists Nat (fun n => n = 0) :=
  Exists.intro Nat (fun n => n = 0) 0 (Eq.refl Nat 0)
example (n : Nat) (h : n = 0) : Exists Nat (fun m => m = 0) :=
  Exists.intro Nat (fun m => m = 0) n h
```

## 7. `section` / `variable`

區段讓「一整組參數 + 一整組引理」不必重複書寫：

```lean
section Ring
variable (R : Type)
variable (add : R → R → R)
variable (zero : R)
variable (add_assoc : (a b c : R) → add (add a b) c = add a (add b c))
variable (add_comm : (a b : R) → add a b = add b a)
variable (add_zero : (a : R) → add a zero = a)

theorem zero_add (a : R) : add zero a = a := by
  rw [add_comm zero a];
  rw [add_zero a]

theorem swap (a b : R) (h : add a b = add b a) : add b a = add a b := by
  rw [h]
end Ring
```

區段內宣告的引理，在區段內使用時會自動套用區段變數：

```lean
section S
variable (α : Type)
variable (f : α → α)
variable (a : α)
axiom h : f a = a
theorem twice : f (f a) = a := by rw [h, h]
end S
```

## 8. 歸納型別與模式匹配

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

`match` 會編譯成 recursor：

```lean
def head (α : Type) (l : List α) : Option α :=
  match l with
  | List.nil => Option.none α
  | List.cons a t => Option.some α a

#eval head Nat (List.cons Nat 7 (List.nil Nat))
```

## 9. `structure`（記錄）

```lean
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}

example (α β : Type) (a : α) (b : β) :
    Eq α (Pair.fst α β (Pair.mk α β a b)) a := Pair.fst_mk α β a b

example (α β : Type) (p : Pair α β) :
    Eq (Pair α β) (Pair.mk α β (Pair.fst α β p) (Pair.snd α β p)) p :=
  Pair.eta α β p

example (α β : Type) (p : Pair α β) : Eq α (p.fst) (Pair.fst α β p) :=
  Eq.refl α (Pair.fst α β p)
```

把代數律打包成一個物件：

```lean
section M
variable (M : Type)
variable (op : M → M → M)
variable (e : M)
structure Monoid where {
  op_assoc : (a b c : M) → op (op a b) c = op a (op b c),
  op_left_id : (a : M) → op e a = a,
  op_right_id : (a : M) → op a e = a
}
theorem left_id_from_comm (m : Monoid) (comm : (a b : M) → op a b = op b a) (a : M) :
    op e a = a := by
  rw [comm e a];
  rw [m.op_right_id a]
end M
```

## 10. 群論與環論

* `examples/group.lean`：由乘法律推出 `inv (inv a) = a`、逆元唯一性、
  `inv (a * b) = inv b * inv a`。
* `examples/ring.lean`：推出 `zero_add`、`add_right_neg`、`neg_neg`、
  `add_left_cancel`、`mul_zero`、`zero_mul`、`mul_neg`。

## 11. 三大定理

見 [theorems.md](theorems.md)。
