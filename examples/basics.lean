-- Mini Lean basics: identity, constant, and composition.
--
-- Everything here is fully explicit: universes are passed by hand, just like
-- a kernel-level subset of Lean.  The engine checks every definition.

def id (α : Type) (x : α) : α := x

def const (α β : Type) (x : α) (y : β) : α := x

def compose (α β γ : Type) (f : β → γ) (g : α → β) (x : α) : γ := f (g x)

def idNat : Nat → Nat := id Nat

#check id
#check compose
#eval id Nat 42
#eval compose Nat Nat Nat (fun n => n + 1) (fun n => n * 2) 20
