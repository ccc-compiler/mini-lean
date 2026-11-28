-- Arithmetic on Nat.
--
-- Numerals are built in, and + - * / ^ reduce on literals.  Definitions are
-- transparent, so `double 3` reduces to `6` during type checking.

def double (n : Nat) : Nat := n + n
def square (n : Nat) : Nat := n * n
def pred (n : Nat) : Nat := n - 1

#eval double 21
#eval square 9
#eval pred 5
#eval 2 ^ 10

-- Definitional equalities are accepted by `rfl`.
example : 2 + 2 = 4 := rfl
example : double 3 = 6 := rfl
example : square 4 = 16 := rfl
example : pred 10 = 9 := rfl
example : 2 ^ 10 = 1024 := rfl

-- The type of equality is checked too.
#check Eq
#check Eq.refl
