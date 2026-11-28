-- Inductive types, recursors and pattern matching.

inductive Colour where {
  red : Colour,
  green : Colour,
  blue : Colour
}

#check Colour.rec
#check Colour.recType

-- The recursor defines functions by structural recursion.
def flip (c : Colour) : Colour :=
  Colour.recType (fun _ => Colour) Colour.green Colour.red Colour.blue c

#eval flip Colour.red

-- The `Prop` recursor eliminates into propositions: every colour is one of
-- the three constructors.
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

-- A recursive inductive type.
inductive Stack (α : Type) where {
  empty : Stack α,
  push : α → Stack α → Stack α
}

def size (α : Type) (s : Stack α) : Nat :=
  Stack.recType α (fun _ => Nat) 0 (fun a s ih => Nat.succ ih) s

#eval size Nat (Stack.push Nat 1 (Stack.push Nat 2 (Stack.empty Nat)))

theorem size_empty (α : Type) : size α (Stack.empty α) = 0 := rfl

theorem size_push (α : Type) (a : α) (s : Stack α) :
    size α (Stack.push α a s) = Nat.succ (size α s) := rfl

-- Pattern matching compiles to the recursor.
def head (α : Type) (l : List α) : Option α :=
  match l with
  | List.nil => Option.none α
  | List.cons a t => Option.some α a

#eval head Nat (List.cons Nat 7 (List.nil Nat))
