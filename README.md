# mini-lean

A tiny, fast **Lean-like dependently typed proof engine** written in Rust.

It implements a real (small) kernel, not an interpreter for a toy surface
syntax:

- dependent function types (`(x : A) → B`, `∀ x : A, B`, `A → B`)
- universes `Prop`, `Type`, `Type n`
- `def`, `theorem`, `example`, `axiom`
- lambdas, application, local `let`
- `Nat` literals and arithmetic (`+ - * / ^`, `Nat.succ`, `Nat.beq`)
- equality `a = b` with `rfl`, symmetry (`Eq.symm`), transitivity
  (`Eq.trans`), and rewriting (`rw`, including reverse `rw [← h]`)
- implicit arguments (`{x : T}`) solved by unification, and `_` holes
- a tiny tactic set behind `by`: `rfl`, `exact`, `assumption`, `rw [h1, h2]`,
  `symm`, `apply`, `have`, and `induction`/`cases` compiled to recursors
- `section` / `variable` blocks: declarations inside a section automatically
  take the section variables as parameters, and section lemmas apply those
  variables automatically
- `inductive` declarations with **definitional** recursors (`Name.rec` into
  `Prop`, `Name.recType` into `Type`), so functions can be defined by
  structural recursion
- `structure` declarations (single-constructor inductives): projections are
  definitions, fields may depend on earlier fields, plus dot notation `r.field`
- `match` expressions, compiled to the recursor of the scrutinee's type
- quotient types: `Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind` with definitional
  reduction, plus the `Quot.sound` axiom
- a built-in prelude (`src/prelude.lean`) with Church-encoded logic: `And`,
  `Or`, `Not`, `Exists`, `Iff`, `True`, `False`, `Ne`, and a `classical` axiom
- `#check` and `#eval`

The type checker uses **normalization by evaluation (NbE)**: terms are
evaluated into semantic values, definitional equality is decided by quotation
and structural comparison, and evaluation uses a persistent environment.
Release builds enable LTO and `opt-level = 3`.

## Documentation

Full documentation lives in [`doc/`](doc/README.md):

- [doc/language.md](doc/language.md) — language reference
- [doc/engine.md](doc/engine.md) — kernel and elaborator architecture
- [doc/tutorial.md](doc/tutorial.md) — hands-on tutorial
- [doc/theorems.md](doc/theorems.md) — how the three classical theorems are proved
- [doc/roadmap.md](doc/roadmap.md) — current limitations and what comes next

## Usage

```sh
cargo run --release -- examples/basics.lean
```

or build the binary once:

```sh
cargo build --release
./target/release/mini-lean examples/proofs.lean
```

Each `#eval` / `#check` prints one line. Errors are reported as
`file:line:col: error: ...`.

## Language subset

```lean
-- definitions, with explicit arguments (like a kernel-facing Lean subset)
def id (α : Type) (x : α) : α := x
def compose (α β γ : Type) (f : β → γ) (g : α → β) (x : α) : γ := f (g x)

-- arithmetic reduces, so definitional equality works
def double (n : Nat) : Nat := n + n
example : double 3 = 6 := rfl

-- propositions are types; proofs are functions
def modus_ponens (p q : Prop) (hp : p) (h : p → q) : q := h hp

-- tactic blocks
example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp
example (p : Prop) (h : p) : p := by assumption

-- rewriting and sections
section Group
variable (G : Type)
variable (mul : G → G → G)
variable (one : G)
variable (inv : G → G)
variable (mul_assoc : (a b c : G) → mul (mul a b) c = mul a (mul b c))
variable (one_mul : (a : G) → mul one a = a)
variable (mul_one : (a : G) → mul a one = a)
variable (mul_right_inv : (a : G) → mul a (inv a) = one)

theorem inv_inv (a : G) : inv (inv a) = a := by
  rw [← one_mul (inv (inv a))];
  rw [← mul_right_inv a];
  rw [mul_assoc a (inv a) (inv (inv a))];
  rw [mul_right_inv (inv a)];
  rw [mul_one a]
end Group

-- records: constructor, projections, computation axioms, dot notation
structure Pair (α β : Type) where {
  fst : α,
  snd : β
}
example (α β : Type) (a : α) (b : β) :
    Eq α (Pair.fst α β (Pair.mk α β a b)) a := Pair.fst_mk α β a b
example (α β : Type) (p : Pair α β) : Eq α (p.fst) (Pair.fst α β p) :=
  Eq.refl α (Pair.fst α β p)

-- logic from the prelude (Church encodings)
example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq
example (p : Prop) (h : Not (Not p)) : p := byContradiction p h

-- evaluation and checking
#eval double 21
#check id
```

Notable restrictions (intentionally, to keep the engine micro-sized):

- no user-declared inductive types or recursors (Nat/Bool/Eq are built in);
  `structure` records are axiomatic, so a field may not depend on an earlier
  field
- no implicit arguments or typeclass resolution; pass universe parameters
  explicitly
- no recursive definitions (recursion is rejected because the name is not in
  scope during its own elaboration)
- `let` uses the `let x := e; body` form (semicolon, not layout)

## Examples

- `examples/basics.lean` — identity, const, composition, polymorphism
- `examples/nat.lean` — arithmetic and `rfl` on literals/definitions
- `examples/logic.lean` — propositional logic via Pi types
- `examples/proofs.lean` — proof terms, tactics, `let`, evaluation
- `examples/group.lean` — group theory in a `section`, proved by rewriting
- `examples/ring.lean` — ring theory: cancellation, `neg_neg`, `mul_zero`,
  `mul_neg`, and friends
- `examples/structures.lean` — records, projections, eta, dot notation
- `examples/inductive.lean` — inductive types, recursors, pattern matching
- `examples/quotient.lean` — the integers as a quotient of pairs of naturals
- `examples/pythagoras.lean` — the Pythagorean theorem (arithmetic and
  inner-product-space forms)
- `examples/ftc.lean` — the Fundamental Theorem of Calculus
- `examples/fta.lean` — the Fundamental Theorem of Algebra

## The three classical theorems

`examples/pythagoras.lean`, `examples/ftc.lean` and `examples/fta.lean` each
prove a headline theorem inside the engine:

- **Pythagoras.** The arithmetic form (a Pythagorean triple exists) is proved
  outright. The geometric form is proved in its algebraic shape: in an
  inner-product space, orthogonal vectors satisfy
  `⟨u+v, u+v⟩ = ⟨u,u⟩ + ⟨v,v⟩`, derived from bilinearity and commutativity by
  rewriting.
- **Fundamental Theorem of Calculus.** Part 1 (differentiating the integral
  recovers the integrand) is taken as the analytic axiom; part 2 (the integral
  of a derivative is the net change) is *derived* from it, using a
  mean-value-style lemma and basic algebra.
- **Fundamental Theorem of Algebra.** Liouville's theorem and the
  analytic facts about `1/p` are taken as axioms; the classical argument
  (no root → `1/p` is bounded and entire → constant → `p` constant) is
  *derived*, using classical logic from the prelude.

The point of these files is the shape of the development: real analysis and
complex analysis are axiomatized at the level where they are genuinely hard,
and everything above that level is machine-checked.

## Tests

```sh
cargo test
```

`tests/examples.rs` runs every file in `examples/` through the engine and
asserts they typecheck. Additional tests cover evaluation, definitional
equality, tactic behavior (including `rw`/`symm`), section variables,
structures and dot notation, the three classical theorems, and rejection of
invalid proofs. It also typechecks every Lean snippet in `doc/`, so the
documentation cannot go stale.

## Layout

| file | role |
| --- | --- |
| `src/lexer.rs` | tokens, comments, positions |
| `src/parser.rs` | recursive-descent + Pratt parser |
| `src/ast.rs` | surface syntax |
| `src/core.rs` | core terms, values, NbE, conversion, builtin prelude |
| `src/prelude.lean` | Church-encoded logic library, loaded before every file |
| `src/elab.rs` | bidirectional elaboration / type checking |
| `src/pretty.rs` | pretty printer for semantic values |
| `src/lib.rs` | command driver |
| `src/main.rs` | CLI |
