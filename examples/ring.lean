-- Ring theory: additive group + multiplicative monoid + distributivity.
--
-- This file derives several standard facts (`zero_add`, `add_right_neg`,
-- `neg_neg`, cancellation, `mul_zero`, `zero_mul`, `mul_neg`) from the ring
-- axioms using rewriting.

section RingTheory

variable (R : Type)
variable (add : R → R → R)
variable (mul : R → R → R)
variable (zero : R)
variable (one : R)
variable (neg : R → R)
variable (add_assoc : (a b c : R) → add (add a b) c = add a (add b c))
variable (add_comm : (a b : R) → add a b = add b a)
variable (add_zero : (a : R) → add a zero = a)
variable (add_left_neg : (a : R) → add (neg a) a = zero)
variable (mul_assoc : (a b c : R) → mul (mul a b) c = mul a (mul b c))
variable (one_mul : (a : R) → mul one a = a)
variable (mul_one : (a : R) → mul a one = a)
variable (mul_add : (a b c : R) → mul a (add b c) = add (mul a b) (mul a c))
variable (add_mul : (a b c : R) → mul (add a b) c = add (mul a c) (mul b c))

theorem zero_add (a : R) : add zero a = a := by
  rw [add_comm zero a];
  rw [add_zero a];
  rfl

theorem add_right_neg (a : R) : add a (neg a) = zero := by
  rw [add_comm a (neg a)];
  rw [add_left_neg a];
  rfl

theorem neg_neg (a : R) : neg (neg a) = a := by
  rw [← add_zero (neg (neg a))];
  rw [← add_left_neg a];
  rw [← add_assoc (neg (neg a)) (neg a) a];
  rw [add_left_neg (neg a)];
  rw [zero_add a];
  rfl

theorem add_left_cancel (a b c : R) (h : add a b = add a c) : b = c := by
  rw [← zero_add b];
  rw [← add_left_neg a];
  rw [add_assoc (neg a) a b];
  rw [h];
  rw [← add_assoc (neg a) a c];
  rw [add_left_neg a];
  rw [zero_add c];
  rfl

theorem mul_zero (a : R) : mul a zero = zero :=
  add_left_cancel (mul a zero) (mul a zero) zero (by
    rw [← mul_add a zero zero];
    rw [add_zero zero];
    rw [add_zero (mul a zero)];
    rfl)

theorem zero_mul (a : R) : mul zero a = zero :=
  add_left_cancel (mul zero a) (mul zero a) zero (by
    rw [← add_mul zero zero a];
    rw [add_zero zero];
    rw [add_zero (mul zero a)];
    rfl)

theorem mul_neg (a b : R) : mul a (neg b) = neg (mul a b) :=
  add_left_cancel (mul a b) (mul a (neg b)) (neg (mul a b))
    (Eq.trans R
      (add (mul a b) (mul a (neg b)))
      zero
      (add (mul a b) (neg (mul a b)))
      (by
        rw [← mul_add a b (neg b)];
        rw [add_right_neg b];
        rw [mul_zero a];
        rfl)
      (Eq.symm R
        (add (mul a b) (neg (mul a b)))
        zero
        (add_right_neg (mul a b))))

end RingTheory

#check neg_neg
#check mul_neg
