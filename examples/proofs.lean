-- Proof terms and a tiny tactic language: `rfl`, `exact`, `assumption`.

def add3 (a b c : Nat) : Nat := a + b + c

example : add3 1 2 3 = 6 := rfl

-- Reflexivity works for any term, even a variable.
example (n : Nat) : n = n := rfl

-- `by` blocks.
example : 2 * 3 = 6 := by rfl

example (p : Prop) (h : p) : p := by assumption

example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp

-- Local `let` definitions are definitionally transparent.
example : (let x := 5; x + x) = 10 := rfl

def twice (n : Nat) : Nat :=
  let m := n + n;
  m

#eval twice 7
example : twice 7 = 14 := rfl
