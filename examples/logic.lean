-- Propositional logic in the style of Lean's dependent function types.
--
-- `Prop` is the sort of propositions, and `p → q` is a Pi type.  A proof of
-- `p → q` is a function from proofs of `p` to proofs of `q`.

def modus_ponens (p q : Prop) (hp : p) (h : p → q) : q := h hp

def k (p q : Prop) (hp : p) : q → p := fun _ => hp

def s (p q r : Prop)
    (h1 : p → q → r) (h2 : p → q) (hp : p) : r :=
  h1 hp (h2 hp)

example (p q : Prop) (hp : p) (h : p → q) : q := h hp

example (p : Prop) (hp : p) : p := hp

example (p q : Prop) (hp : p) (hq : q) : p := k p q hp hq

example (p q r : Prop)
    (h1 : p → q → r) (h2 : p → q) (hp : p) : r :=
  s p q r h1 h2 hp

#check modus_ponens
#check k
