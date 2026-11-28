# mini-lean

A tiny, fast **Lean-like dependently typed proof engine** written in Rust.

It implements a real (small) kernel, not an interpreter for a toy surface
syntax:

- dependent function types (`(x : A) → B`, `∀ x : A, B`, `A → B`)
- universes `Prop`, `Type`, `Type n`
- `def`, `theorem`, `example`, `axiom`
- lambdas, application, local `let`
- `Nat` literals and arithmetic (`+ - * / ^`, `Nat.succ`, `Nat.beq`)
- equality `a = b` with `rfl`, plus a tiny tactic set (`rfl`, `exact`,
  `assumption`) behind `by`
- `#check` and `#eval`

The type checker uses **normalization by evaluation (NbE)**: terms are
evaluated into semantic values, definitional equality is decided by quotation
and structural comparison, and evaluation uses a persistent environment.
Release builds enable LTO and `opt-level = 3`.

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

-- evaluation and checking
#eval double 21
#check id
```

Notable restrictions (intentionally, to keep the engine micro-sized):

- no user-declared inductive types or recursors (Nat/Bool/Eq are built in)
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

## Tests

```sh
cargo test
```

`tests/examples.rs` runs every file in `examples/` through the engine and
asserts they typecheck. Additional tests cover evaluation, definitional
equality, tactic behavior, and rejection of invalid proofs.

## Layout

| file | role |
| --- | --- |
| `src/lexer.rs` | tokens, comments, positions |
| `src/parser.rs` | recursive-descent + Pratt parser |
| `src/ast.rs` | surface syntax |
| `src/core.rs` | core terms, values, NbE, conversion, prelude |
| `src/elab.rs` | bidirectional elaboration / type checking |
| `src/pretty.rs` | pretty printer for semantic values |
| `src/lib.rs` | command driver |
| `src/main.rs` | CLI |
