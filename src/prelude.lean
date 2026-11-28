-- Church-encoded logic, loaded before every source file.

def False : Prop := (p : Prop) → p
def True : Prop := (p : Prop) → p → p
def Not (p : Prop) : Prop := p → False
def And (p q : Prop) : Prop := (r : Prop) → (p → q → r) → r
def Or (p q : Prop) : Prop := (r : Prop) → (p → r) → (q → r) → r
def Exists (α : Type) (p : α → Prop) : Prop :=
  (r : Prop) → ((x : α) → p x → r) → r
def Iff (p q : Prop) : Prop := And (p → q) (q → p)
def Ne (α : Type) (a b : α) : Prop := Not (Eq α a b)

theorem False.elim (p : Prop) (h : False) : p := h p

theorem And.intro (p q : Prop) (hp : p) (hq : q) : And p q :=
  fun r h => h hp hq
theorem And.left (p q : Prop) (h : And p q) : p :=
  h p (fun hp hq => hp)
theorem And.right (p q : Prop) (h : And p q) : q :=
  h q (fun hp hq => hq)
theorem And.elim (p q r : Prop) (h : And p q) (k : p → q → r) : r :=
  h r k

theorem Or.inl (p q : Prop) (hp : p) : Or p q :=
  fun r hl hr => hl hp
theorem Or.inr (p q : Prop) (hq : q) : Or p q :=
  fun r hl hr => hr hq
theorem Or.elim (p q r : Prop) (h : Or p q) (hp : p → r) (hq : q → r) : r :=
  h r hp hq

theorem Exists.intro (α : Type) (p : α → Prop) (x : α) (h : p x) : Exists α p :=
  fun r k => k x h
theorem Exists.elim (α : Type) (p : α → Prop) (r : Prop)
    (h : Exists α p) (k : (x : α) → p x → r) : r :=
  h r k

theorem Iff.intro (p q : Prop) (hpq : p → q) (hqp : q → p) : Iff p q :=
  And.intro (p → q) (q → p) hpq hqp
theorem Iff.mp (p q : Prop) (h : Iff p q) : p → q :=
  And.left (p → q) (q → p) h
theorem Iff.mpr (p q : Prop) (h : Iff p q) : q → p :=
  And.right (p → q) (q → p) h

theorem Not.elim (p q : Prop) (h : Not p) (hp : p) : q :=
  False.elim q (h hp)

-- Classical reasoning is an explicit axiom, so the constructive core stays
-- separate from proofs that genuinely need it.
axiom classical : (p : Prop) → Not (Not p) → p
theorem byContradiction (p : Prop) (h : Not (Not p)) : p := classical p h

-- Inductive types with definitional recursors.
inductive List (α : Type) where {
  nil : List α,
  cons : α → List α → List α
}

inductive Option (α : Type) where {
  none : Option α,
  some : α → Option α
}

-- Quotient types: the types are declared here; the kernel supplies the
-- computation for Quot, Quot.mk, Quot.lift and Quot.ind (see install_quot).
axiom Quot (α : Type) (r : α → α → Prop) : Type
axiom Quot.mk (α : Type) (r : α → α → Prop) (a : α) : Quot α r
axiom Quot.lift (α β : Type) (r : α → α → Prop) (f : α → β)
    (h : (a b : α) → r a b → Eq β (f a) (f b)) (q : Quot α r) : β
axiom Quot.ind (α : Type) (r : α → α → Prop) (m : Quot α r → Prop)
    (h : (a : α) → m (Quot.mk α r a)) (q : Quot α r) : m q
-- The only genuine axiom: related elements have equal quotients.
axiom Quot.sound (α : Type) (r : α → α → Prop) (a b : α) (h : r a b) :
    Eq (Quot α r) (Quot.mk α r a) (Quot.mk α r b)
