# 三大定理的開發

本文件說明 `examples/pythagoras.lean`、`examples/ftc.lean`、`examples/fta.lean`
中三個定理的**命題形式**、**哪些是公理**、以及**哪些是機器檢查的推導**。

> 原則：分析與代數中「真正困難」的部分以公理形式固定下來（與數學上把
> 實數完备性、Liouville 定理當作假設的做法一致），其餘部分全部由引擎檢查。

---

## 1. 畢氏定理

### 命題形式

引擎中的畢氏定理有兩種形式。

**(a) 算術形式**——存在畢氏三元組：

```lean
def Pythagorean (a b c : Nat) : Prop := a^2 + b^2 = c^2

theorem pythagorean_triple :
    Exists Nat (fun a => Exists Nat (fun b => Exists Nat (fun c => Pythagorean a b c))) :=
  Exists.intro Nat (fun a => Exists Nat (fun b => Exists Nat (fun c => Pythagorean a b c)))
    3 (Exists.intro Nat (fun b => Exists Nat (fun c => Pythagorean 3 b c))
      4 (Exists.intro Nat (fun c => Pythagorean 3 4 c)
        5 rfl))
```

`(3, 4, 5)` 由 `rfl` 檢查（`Nat` 運算會實際計算）。

**(b) 幾何形式（解析／代數形狀）**——在內積空間中，正交向量滿足畢氏恆等式。
用 section 變數描述一個抽象的內積空間：

```lean
section InnerProduct
variable (R : Type)
variable (add : R → R → R)
variable (zero : R)
variable (dot : R → R → R)
variable (add_assoc : (a b c : R) → add (add a b) c = add a (add b c))
variable (add_comm : (a b : R) → add a b = add b a)
variable (add_zero : (a : R) → add a zero = a)
variable (dot_add_left : (a b c : R) → dot (add a b) c = add (dot a c) (dot b c))
variable (dot_add_right : (a b c : R) → dot a (add b c) = add (dot a b) (dot a c))
variable (dot_comm : (a b : R) → dot a b = dot b a)

theorem zero_add (a : R) : add zero a = a := by
  rw [add_comm zero a];
  rw [add_zero a]

theorem pythagoras (u v : R) (h : dot u v = zero) :
    dot (add u v) (add u v) = add (dot u u) (dot v v) := by
  rw [dot_add_left u v (add u v)];
  rw [dot_add_right u u v];
  rw [dot_add_right v u v];
  rw [dot_comm v u];
  rw [h];
  rw [add_zero (dot u u)];
  rw [zero_add (dot v v)]
end InnerProduct
```

`dot u v = zero` 表示 `u ⊥ v`，`dot u u` 是 `u` 的長度平方。證明步驟：

1. 以雙線性展開 `⟨u+v, u+v⟩`；
2. 用對稱性把 `⟨v,u⟩` 換成 `⟨u,v⟩`；
3. 用正交假設 `h` 把兩個交叉項都消成 `zero`；
4. 用 `add_zero` / `zero_add` 收拾。

### 公理

雙線性、對稱、半群與零元律都是 section 變數（即假設）。定理本身是
**完全推導**的。

---

## 2. 微積分基本定理

### 設定

實數、導數與積分以公理引入：

```lean
axiom Real : Type
axiom Real.add : Real → Real → Real
axiom Real.sub : Real → Real → Real
axiom Real.zero : Real
axiom Real.deriv : (Real → Real) → Real → Real
axiom Real.integral : (Real → Real) → Real → Real → Real
```

### 公理（解析輸入）

| 公理 | 內容 |
| --- | --- |
| `FTC_part1` | `deriv (fun y => integral f a y) x = f x`（微分積分得被積函數） |
| `deriv_sub_eq_zero_constant` | 若 `F - G` 導數恆為 0，則 `F x - F y = G x - G y`（中值定理推論） |
| `deriv_sub` | `deriv (F - G) x = deriv F x - deriv G x` |
| `integral_same` | `integral f a a = zero` |
| `sub_self`、`sub_zero` | `x - x = zero`、`x - zero = x` |

### 推導

Part 2（微分的積分等於淨變化）**是定理**：

```lean
axiom Real : Type
axiom Real.sub : Real → Real → Real
axiom Real.zero : Real
axiom Real.deriv : (Real → Real) → Real → Real
axiom Real.integral : (Real → Real) → Real → Real → Real
axiom deriv_sub (F G : Real → Real) (x : Real) :
    Real.deriv (fun y => Real.sub (F y) (G y)) x =
    Real.sub (Real.deriv F x) (Real.deriv G x)
axiom sub_self (x : Real) : Real.sub x x = Real.zero
axiom sub_zero (x : Real) : Real.sub x Real.zero = x
axiom integral_same (f : Real → Real) (a : Real) :
    Real.integral f a a = Real.zero
axiom FTC_part1 (f : Real → Real) (a x : Real) :
    Real.deriv (fun y => Real.integral f a y) x = f x
axiom deriv_sub_eq_zero_constant (F G : Real → Real)
    (h : (x : Real) → Real.deriv (fun y => Real.sub (F y) (G y)) x = Real.zero)
    (x y : Real) :
    Real.sub (F x) (F y) = Real.sub (G x) (G y)

def antideriv (f : Real → Real) (a : Real) : Real → Real :=
  fun x => Real.integral (fun y => Real.deriv f y) a x

theorem deriv_antideriv (f : Real → Real) (a x : Real) :
    Real.deriv (antideriv f a) x = Real.deriv f x :=
  FTC_part1 (fun y => Real.deriv f y) a x

theorem sub_deriv_zero (f : Real → Real) (a : Real) :
    (x : Real) → Real.deriv (fun y => Real.sub (antideriv f a y) (f y)) x = Real.zero :=
  fun x => by
    rw [deriv_sub (antideriv f a) f x];
    rw [deriv_antideriv f a x];
    rw [sub_self (Real.deriv f x)]

theorem FTC_part2 (f : Real → Real) (a b : Real) :
    Real.integral (fun x => Real.deriv f x) a b =
    Real.sub (f b) (f a) := by
  rw [← sub_zero (antideriv f a b)];
  rw [← integral_same (fun x => Real.deriv f x) a];
  rw [deriv_sub_eq_zero_constant (antideriv f a) f (sub_deriv_zero f a) b a]
```

推理線索：

1. `antideriv f a x = ∫_a^x f′`；由 `FTC_part1`，它的導數就是 `f′`；
2. 因此 `antideriv f a - f` 的導數恆為 0；
3. 由中值定理推論，`antideriv f a - f` 在任何兩點的差相同；
4. 取 `a` 與 `b`，並用 `integral_same`（`∫_a^a = 0`）與 `sub_zero`，得到
   `∫_a^b f′ = f b - f a`。

Part 1 本身是公理（它是微積分基本定理中最需要分析工具的一半）。

---

## 3. 代數基本定理

### 設定

複數與多項式同樣以公理引入：

```lean
axiom Complex : Type
axiom Complex.zero : Complex
axiom Complex.inv : Complex → Complex
axiom Polynomial : Type
axiom Polynomial.eval : Polynomial → Complex → Complex
axiom IsConstant (f : Complex → Complex) : Prop
axiom Entire (f : Complex → Complex) : Prop
axiom Bounded (f : Complex → Complex) : Prop
axiom Nonconstant (p : Polynomial) : Prop
```

### 公理（複分析輸入）

| 公理 | 內容 |
| --- | --- |
| `liouville` | 整函數且有界 ⇒ 為常數（Liouville 定理） |
| `poly_entire` | 多項式是整函數 |
| `poly_inv_entire` | `p` 無零點時 `1/p` 是整函數 |
| `poly_inv_bounded` | `p` 無零點時 `1/p` 有界 |
| `inv_constant` | `1/f` 為常數 ⇒ `f` 為常數 |
| `nonconstant_not_constant` | 非恆定多項式不是常數函數 |

### 推導

先證「每個多項式不是常數就是有零點」：

```lean
axiom Complex : Type
axiom Complex.zero : Complex
axiom Complex.inv : Complex → Complex
axiom Polynomial : Type
axiom Polynomial.eval : Polynomial → Complex → Complex
axiom IsConstant (f : Complex → Complex) : Prop
axiom Entire (f : Complex → Complex) : Prop
axiom Bounded (f : Complex → Complex) : Prop
axiom Nonconstant (p : Polynomial) : Prop
axiom poly_entire (p : Polynomial) : Entire (fun z => Polynomial.eval p z)
axiom poly_inv_entire (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Entire (fun z => Complex.inv (Polynomial.eval p z))
axiom poly_inv_bounded (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Bounded (fun z => Complex.inv (Polynomial.eval p z))
axiom liouville (f : Complex → Complex) : Entire f → Bounded f → IsConstant f
axiom inv_constant (f : Complex → Complex) :
    IsConstant (fun z => Complex.inv (f z)) → IsConstant f
axiom nonconstant_not_constant (p : Polynomial) :
    Nonconstant p → Not (IsConstant (fun z => Polynomial.eval p z))

theorem FTA_or (p : Polynomial) :
    Or (IsConstant (fun z => Polynomial.eval p z))
       (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)) :=
  classical (Or (IsConstant (fun z => Polynomial.eval p z))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))
    (fun h : (Not (Or (IsConstant (fun z => Polynomial.eval p z))
      (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))) =>
      let hno : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero) :=
        fun z hz => h (Or.inr
          (IsConstant (fun z => Polynomial.eval p z))
          (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
          (Exists.intro Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) z hz));
      let hent := poly_inv_entire p hno;
      let hbnd := poly_inv_bounded p hno;
      let hconst := liouville (fun z => Complex.inv (Polynomial.eval p z)) hent hbnd;
      h (Or.inl
        (IsConstant (fun z => Polynomial.eval p z))
        (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
        (inv_constant (fun z => Polynomial.eval p z) hconst)))
```

再推出標準形式：

```lean
axiom Complex : Type
axiom Complex.zero : Complex
axiom Complex.inv : Complex → Complex
axiom Polynomial : Type
axiom Polynomial.eval : Polynomial → Complex → Complex
axiom IsConstant (f : Complex → Complex) : Prop
axiom Entire (f : Complex → Complex) : Prop
axiom Bounded (f : Complex → Complex) : Prop
axiom Nonconstant (p : Polynomial) : Prop
axiom poly_inv_entire (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Entire (fun z => Complex.inv (Polynomial.eval p z))
axiom poly_inv_bounded (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Bounded (fun z => Complex.inv (Polynomial.eval p z))
axiom liouville (f : Complex → Complex) : Entire f → Bounded f → IsConstant f
axiom inv_constant (f : Complex → Complex) :
    IsConstant (fun z => Complex.inv (f z)) → IsConstant f
axiom nonconstant_not_constant (p : Polynomial) :
    Nonconstant p → Not (IsConstant (fun z => Polynomial.eval p z))

theorem FTA_or (p : Polynomial) :
    Or (IsConstant (fun z => Polynomial.eval p z))
       (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)) :=
  classical (Or (IsConstant (fun z => Polynomial.eval p z))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))
    (fun h : (Not (Or (IsConstant (fun z => Polynomial.eval p z))
      (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))) =>
      let hno : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero) :=
        fun z hz => h (Or.inr
          (IsConstant (fun z => Polynomial.eval p z))
          (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
          (Exists.intro Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) z hz));
      let hent := poly_inv_entire p hno;
      let hbnd := poly_inv_bounded p hno;
      let hconst := liouville (fun z => Complex.inv (Polynomial.eval p z)) hent hbnd;
      h (Or.inl
        (IsConstant (fun z => Polynomial.eval p z))
        (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
        (inv_constant (fun z => Polynomial.eval p z) hconst)))

theorem FTA (p : Polynomial) (h : Nonconstant p) :
    Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) :=
  Or.elim
    (IsConstant (fun z => Polynomial.eval p z))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
    (FTA_or p)
    (fun hc => False.elim
      (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
      (nonconstant_not_constant p h hc))
    (fun hr => hr)
```

推理線索：

1. 假設 `p` 沒有零點（得到 `hno`）；
2. 則 `1/p` 既是整函數又是有界（`poly_inv_entire` / `poly_inv_bounded`）；
3. Liouville 定理 ⇒ `1/p` 是常數；
4. `inv_constant` ⇒ `p` 是常數；
5. 與「非常數」矛盾，所以 `p` 必有零點。

反證法用到 prelude 的 `classical`（雙否定消去）與 `Or` / `Exists` 的
Church 編碼。

---

## 檢查方式

```sh
cargo run -- examples/pythagoras.lean
cargo run -- examples/ftc.lean
cargo run -- examples/fta.lean
```

三個檔案都會安靜通過（只有檔末的 `#check` 會印出型別）。
`tests/examples.rs` 中的 `the_three_classical_theorems_are_proved` 會在
`cargo test` 時一併檢查。
