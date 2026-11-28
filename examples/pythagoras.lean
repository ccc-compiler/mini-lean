-- The Pythagorean theorem, in two forms.
--
-- 1. The arithmetic form: there is a Pythagorean triple.
-- 2. The algebraic/analytic form: in an inner-product space, orthogonal
--    vectors satisfy the Pythagorean identity for squared lengths.

def Pythagorean (a b c : Nat) : Prop := a^2 + b^2 = c^2

theorem pythagorean_triple :
    Exists Nat (fun a => Exists Nat (fun b => Exists Nat (fun c => Pythagorean a b c))) :=
  Exists.intro Nat (fun a => Exists Nat (fun b => Exists Nat (fun c => Pythagorean a b c)))
    3 (Exists.intro Nat (fun b => Exists Nat (fun c => Pythagorean 3 b c))
      4 (Exists.intro Nat (fun c => Pythagorean 3 4 c)
        5 rfl))

#check pythagorean_triple

-- Abstract inner-product space: `dot u v = 0` means `u` and `v` are
-- orthogonal, and `dot u u` is the squared length of `u`.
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

#check pythagoras
