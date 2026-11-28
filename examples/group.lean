-- Group theory, written in the mini-Lean kernel style.
--
-- `section` + `variable` bind the carrier, the operations, and the group laws.
-- Every declaration inside the section automatically receives those variables
-- as parameters, and uses of earlier lemmas inside the section get the
-- variables applied automatically.
--
-- The proofs use the `rw` tactic (including reverse rewriting with `←`) and a
-- little equational reasoning built on Eq.rec/Eq.symm.

section GroupTheory

variable (G : Type)
variable (mul : G → G → G)
variable (one : G)
variable (inv : G → G)
variable (mul_assoc : (a b c : G) → mul (mul a b) c = mul a (mul b c))
variable (one_mul : (a : G) → mul one a = a)
variable (mul_one : (a : G) → mul a one = a)
variable (mul_left_inv : (a : G) → mul (inv a) a = one)
variable (mul_right_inv : (a : G) → mul a (inv a) = one)

theorem inv_mul_cancel (a : G) : mul (inv a) a = one := mul_left_inv a

theorem inv_inv (a : G) : inv (inv a) = a := by
  rw [← one_mul (inv (inv a))];
  rw [← mul_right_inv a];
  rw [mul_assoc a (inv a) (inv (inv a))];
  rw [mul_right_inv (inv a)];
  rw [mul_one a];
  rfl

theorem inv_unique (a x : G) (h : mul x a = one) : x = inv a := by
  rw [← mul_one x];
  rw [← mul_right_inv a];
  rw [← mul_assoc x a (inv a)];
  rw [h];
  rw [one_mul (inv a)];
  rfl

theorem mul_inv_rev_aux (a b : G) :
    mul (mul (inv b) (inv a)) (mul a b) = one := by
  rw [mul_assoc (inv b) (inv a) (mul a b)];
  rw [← mul_assoc (inv a) a b];
  rw [mul_left_inv a];
  rw [one_mul b];
  rw [mul_left_inv b];
  rfl

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  rw [← inv_unique (mul a b) (mul (inv b) (inv a)) (mul_inv_rev_aux a b)];
  rfl

end GroupTheory

#check inv_inv
#check mul_inv_rev
