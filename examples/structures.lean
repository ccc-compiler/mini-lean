-- Structures: records with a constructor, projections, and computation axioms.
--
-- `structure Name (params) where { field : type, ... }` generates
--   Name        : (params) -> Type
--   Name.mk     : (params) -> fields -> Name params
--   Name.field  : (params) -> Name params -> field type
--   Name.field_mk, Name.eta : the computation and eta laws.

structure Pair (α β : Type) where {
  fst : α,
  snd : β
}

example (α β : Type) (a : α) (b : β) :
    Eq α (Pair.fst α β (Pair.mk α β a b)) a :=
  Pair.fst_mk α β a b

example (α β : Type) (p : Pair α β) :
    Eq (Pair α β) (Pair.mk α β (Pair.fst α β p) (Pair.snd α β p)) p :=
  Pair.eta α β p

example (α β : Type) (p : Pair α β) :
    Eq α (p.fst) (Pair.fst α β p) :=
  Eq.refl α (Pair.fst α β p)

-- An algebraic structure: the laws of a monoid, bundled into one object.
section MonoidLaws

variable (M : Type)
variable (op : M → M → M)
variable (e : M)

structure Monoid where {
  op_assoc : (a b c : M) → op (op a b) c = op a (op b c),
  op_left_id : (a : M) → op e a = a,
  op_right_id : (a : M) → op a e = a
}

-- Left identity follows from right identity plus commutativity.
theorem left_id_from_comm (m : Monoid) (comm : (a b : M) → op a b = op b a) (a : M) :
    op e a = a := by
  rw [comm e a];
  rw [m.op_right_id a]

#check left_id_from_comm

end MonoidLaws
