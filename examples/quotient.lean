-- Quotient types: the integers as a quotient of pairs of naturals.
--
-- A pair (a, b) represents the integer a - b; two pairs represent the same
-- integer when a + b' = b + a'.  `Quot.sound` relates representatives,
-- `Quot.lift` defines functions on the quotient, and `Quot.mk` reduces
-- definitionally.

structure Pair (α β : Type) where {
  fst : α,
  snd : β
}

def intRel (p q : Pair Nat Nat) : Prop :=
  Eq Nat
    (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))
    (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))

def Int : Type := Quot (Pair Nat Nat) intRel

def intOf (a b : Nat) : Int :=
  Quot.mk (Pair Nat Nat) intRel (Pair.mk Nat Nat a b)

-- (1, 2) and (2, 3) both represent -1: 1 + 3 = 2 + 2.
theorem int_one_two_eq_two_three :
    Eq Int (intOf 1 2) (intOf 2 3) :=
  Quot.sound (Pair Nat Nat) intRel
    (Pair.mk Nat Nat 1 2) (Pair.mk Nat Nat 2 3)
    (Eq.refl Nat (Nat.add 1 3))

-- (0, 0) and (1, 1) both represent 0.
theorem int_zero_eq :
    Eq Int (intOf 0 0) (intOf 1 1) :=
  Quot.sound (Pair Nat Nat) intRel
    (Pair.mk Nat Nat 0 0) (Pair.mk Nat Nat 1 1)
    (Eq.refl Nat (Nat.add 0 1))

-- The representative swap (a, b) ↦ (b, a) respects the relation.
def intSwap (p : Pair Nat Nat) : Pair Nat Nat :=
  Pair.mk Nat Nat (Pair.snd Nat Nat p) (Pair.fst Nat Nat p)

theorem intSwap_respects (p q : Pair Nat Nat) (h : intRel p q) :
    intRel (intSwap p) (intSwap q) :=
  Eq.symm Nat
    (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))
    (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))
    h

-- Negation on the integers, defined by lifting the representative swap.
def intNeg (x : Int) : Int :=
  Quot.lift (Pair Nat Nat) Int intRel
    (fun p => intOf (Pair.snd Nat Nat p) (Pair.fst Nat Nat p))
    (fun p q h =>
      Quot.sound (Pair Nat Nat) intRel (intSwap p) (intSwap q)
        (intSwap_respects p q h))
    x

-- Lifting is computational: it reduces on Quot.mk.
#eval intNeg (intOf 3 5)
