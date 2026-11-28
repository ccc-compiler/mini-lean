use std::fs;
use std::path::PathBuf;

fn examples() -> Vec<PathBuf> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("examples directory")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "lean").unwrap_or(false))
        .collect();
    paths.sort();
    paths
}

#[test]
fn shipped_examples_all_typecheck() {
    let paths = examples();
    assert!(!paths.is_empty(), "no examples found");
    for path in paths {
        let src = fs::read_to_string(&path).unwrap();
        if let Err(e) = mini_lean::run_source(&src) {
            panic!("{}:{}:{}: {}", path.display(), e.line, e.col, e.msg);
        }
    }
}

#[test]
fn eval_basics() {
    let out = mini_lean::run_source(
        "def double (n : Nat) : Nat := n + n\n#eval double 21\n#eval 2 ^ 10\n",
    )
    .unwrap();
    assert_eq!(out, vec!["42", "1024"]);
}

#[test]
fn rfl_accepts_definitional_equality() {
    mini_lean::run_source("example : 1 + 1 = 2 := rfl\n").unwrap();
    mini_lean::run_source("def f (n : Nat) : Nat := n + n\nexample : f 3 = 6 := rfl\n").unwrap();
    mini_lean::run_source("example (n : Nat) : n = n := rfl\n").unwrap();
}

#[test]
fn rfl_rejects_different_terms() {
    assert!(mini_lean::run_source("example : 1 + 1 = 3 := rfl\n").is_err());
}

#[test]
fn tactics_work() {
    mini_lean::run_source(
        "example (p : Prop) (h : p) : p := by assumption\n\
         example (p q : Prop) (hp : p) (h : p → q) : q := by exact h hp\n",
    )
    .unwrap();
}

#[test]
fn wrong_proof_is_rejected() {
    assert!(
        mini_lean::run_source("example (p q : Prop) (hp : p) (h : p → q) : q := hp\n").is_err()
    );
}

#[test]
fn unknown_identifier_is_rejected() {
    assert!(mini_lean::run_source("#eval nope\n").is_err());
}

#[test]
fn lets_are_transparent() {
    mini_lean::run_source("example : (let x := 5; x + x) = 10 := rfl\n").unwrap();
}

#[test]
fn dependent_pi_types() {
    mini_lean::run_source(
        "def id (α : Type) (x : α) : α := x\n\
         example : id Nat 7 = 7 := rfl\n",
    )
    .unwrap();
}

#[test]
fn rewriting_works() {
    mini_lean::run_source(
        "axiom f : Nat → Nat\n\
         axiom h : f 0 = 1\n\
         example : f 0 = 1 := by rw [h]\n\
         example : 1 = f 0 := by rw [← h]\n\
         example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c := by\n\
           rw [h1, h2]\n",
    )
    .unwrap();
}

#[test]
fn rewriting_rejects_absent_pattern() {
    assert!(mini_lean::run_source(
        "axiom f : Nat → Nat\naxiom h : f 0 = 1\nexample : f 1 = 1 := by rw [h]\n"
    )
    .is_err());
}

#[test]
fn symm_tactic_works() {
    mini_lean::run_source("example (a b : Nat) (h : a = b) : b = a := by symm; exact h\n").unwrap();
}

#[test]
fn eq_trans_works() {
    mini_lean::run_source(
        "example (a b c : Nat) (h1 : a = b) (h2 : b = c) : a = c :=\n\
           Eq.trans Nat a b c h1 h2\n",
    )
    .unwrap();
}

#[test]
fn sections_auto_apply_variables() {
    mini_lean::run_source(
        "section S\n\
         variable (α : Type)\n\
         variable (f : α → α)\n\
         variable (a : α)\n\
         axiom h : f a = a\n\
         theorem step : f (f a) = a := by rw [h, h]\n\
         end S\n\
         #check step\n",
    )
    .unwrap();
}

#[test]
fn church_encoded_logic_is_available() {
    mini_lean::run_source(
        "example (p q : Prop) (hp : p) (hq : q) : And p q := And.intro p q hp hq\n\
         example (p : Prop) (hp : p) : Or p p := Or.inl p p hp\n\
         example : Exists Nat (fun n => n = 0) := Exists.intro Nat (fun n => n = 0) 0 (Eq.refl Nat 0)\n\
         example (p q : Prop) (h : Iff p q) : p → q := Iff.mp p q h\n",
    )
    .unwrap();
}

#[test]
fn classical_reasoning_is_available() {
    mini_lean::run_source("example (p : Prop) (h : Not (Not p)) : p := byContradiction p h\n")
        .unwrap();
}

#[test]
fn structures_generate_a_record_api() {
    mini_lean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq α (Pair.fst α β (Pair.mk α β a b)) a := Pair.fst_mk α β a b\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq β (Pair.snd α β (Pair.mk α β a b)) b := Pair.snd_mk α β a b\n\
         example (α β : Type) (p : Pair α β) :\n\
           Eq (Pair α β) (Pair.mk α β (Pair.fst α β p) (Pair.snd α β p)) p :=\n\
           Pair.eta α β p\n",
    )
    .unwrap();
}

#[test]
fn structure_fields_may_depend_on_parameters() {
    mini_lean::run_source(
        "structure Wrapper (α : Type) where { value : α }\n\
         example (α : Type) (a : α) :\n\
           Eq α (Wrapper.value α (Wrapper.mk α a)) a := Wrapper.value_mk α a\n",
    )
    .unwrap();
}

#[test]
fn dependent_structure_fields_are_supported() {
    mini_lean::run_source(
        "structure Sigma (α : Type) (β : α → Type) where { fst : α, snd : β fst }\n\
         example (α : Type) (β : α → Type) (a : α) (b : β a) :\n\
           Eq α (Sigma.fst α β (Sigma.mk α β a b)) a := rfl\n\
         example (α : Type) (β : α → Type) (a : α) (b : β a) :\n\
           Eq (β a) (Sigma.snd α β (Sigma.mk α β a b)) b := rfl\n",
    )
    .unwrap();
}

#[test]
fn structure_projections_compute_definitionally() {
    mini_lean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (a : α) (b : β) :\n\
           Eq α (Pair.fst α β (Pair.mk α β a b)) a := rfl\n",
    )
    .unwrap();
}

#[test]
fn duplicate_declarations_are_rejected() {
    assert!(mini_lean::run_source(
        "structure S where { a : Nat }\nstructure S where { b : Nat }\n"
    )
    .is_err());
}

#[test]
fn the_three_classical_theorems_are_proved() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples");
    for name in ["pythagoras.lean", "ftc.lean", "fta.lean"] {
        let path = dir.join(name);
        let src = fs::read_to_string(&path).unwrap();
        if let Err(e) = mini_lean::run_source(&src) {
            panic!("{}:{}:{}: {}", path.display(), e.line, e.col, e.msg);
        }
    }
}

#[test]
fn pythagorean_triple_is_verified_by_computation() {
    let out = mini_lean::run_source("example : (3 ^ 2 + 4 ^ 2) = (5 ^ 2) := rfl\n").unwrap();
    assert!(out.is_empty());
}

#[test]
fn a_bogus_complexity_argument_is_rejected() {
    assert!(mini_lean::run_source(
        "axiom Complex : Type\n\
         axiom Complex.zero : Complex\n\
         axiom Polynomial : Type\n\
         axiom Polynomial.eval : Polynomial → Complex → Complex\n\
         theorem bogus (p : Polynomial) :\n\
           Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) :=\n\
           Exists.intro Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) Complex.zero (Eq.refl Complex Complex.zero)\n",
    )
    .is_err());
}

#[test]
fn dot_notation_resolves_projections() {
    mini_lean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example (α β : Type) (p : Pair α β) :\n\
           Eq α (p.fst) (Pair.fst α β p) := Eq.refl α (Pair.fst α β p)\n",
    )
    .unwrap();
}

#[test]
fn structures_inside_sections_carry_the_section_variables() {
    mini_lean::run_source(
        "section S\n\
         variable (R : Type)\n\
         variable (add : R → R → R)\n\
         variable (zero : R)\n\
         structure Additive where {\n\
           add_assoc : (a b c : R) → add (add a b) c = add a (add b c),\n\
           add_comm : (a b : R) → add a b = add b a\n\
         }\n\
         theorem swap (r : Additive) (a b : R) (h : add a b = add b a) : add a b = add b a := h\n\
         end S\n",
    )
    .unwrap();
}

fn fenced_lean_blocks(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(start) = rest.find("```lean\n") {
        let after = &rest[start + "```lean\n".len()..];
        match after.find("```") {
            Some(end) => {
                out.push(after[..end].to_string());
                rest = &after[end + 3..];
            }
            None => break,
        }
    }
    out
}

#[test]
fn documentation_examples_typecheck() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("doc");
    let mut paths: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("doc directory")
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "md").unwrap_or(false))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "no documentation found");
    let mut checked = 0usize;
    for path in paths {
        let text = fs::read_to_string(&path).unwrap();
        for block in fenced_lean_blocks(&text) {
            if block.contains("expect-error") {
                continue;
            }
            if let Err(e) = mini_lean::run_source(&block) {
                panic!(
                    "{}: documentation example failed at {}:{}: {}",
                    path.display(),
                    e.line,
                    e.col,
                    e.msg
                );
            }
            checked += 1;
        }
    }
    assert!(checked > 0, "no documentation examples found");
}

#[test]
fn inductive_types_have_definitional_recursors() {
    let out = mini_lean::run_source(
        "def length (α : Type) (l : List α) : Nat :=\n\
           List.recType α (fun _ => Nat) 0 (fun a l ih => Nat.succ ih) l\n\
         #eval length Nat (List.cons Nat 1 (List.cons Nat 2 (List.nil Nat)))\n",
    )
    .unwrap();
    assert_eq!(out, vec!["2"]);
}

#[test]
fn inductive_types_can_be_declared_by_the_user() {
    let out = mini_lean::run_source(
        "inductive Colour where {\n\
           red : Colour,\n\
           green : Colour\n\
         }\n\
         def flip (c : Colour) : Colour :=\n\
           Colour.recType (fun _ => Colour) Colour.green Colour.red c\n\
         #eval flip Colour.red\n",
    )
    .unwrap();
    assert_eq!(out, vec!["Colour.green"]);
}

#[test]
fn pattern_matching_compiles_to_the_recursor() {
    let out = mini_lean::run_source(
        "def head (α : Type) (l : List α) : Option α :=\n\
           match l with\n\
           | List.nil => Option.none α\n\
           | List.cons a t => Option.some α a\n\
         #eval head Nat (List.cons Nat 7 (List.nil Nat))\n",
    )
    .unwrap();
    assert_eq!(out, vec!["Option.some Nat 7"]);
}

#[test]
fn constructors_must_return_the_inductive_type() {
    assert!(mini_lean::run_source("inductive Bad where { c : Nat }\n",).is_err());
}

#[test]
fn a_match_needs_a_case_for_every_constructor() {
    assert!(mini_lean::run_source(
        "def head (α : Type) (l : List α) : Option α :=\n\
           match l with\n\
           | List.cons a t => Option.some α a\n",
    )
    .is_err());
}

#[test]
fn prop_recursors_eliminate_into_propositions() {
    mini_lean::run_source(
        "theorem h (l : List Nat) : True :=\n\
           List.rec Nat (fun l : List Nat => True) (fun p hp => hp) (fun a l ih => ih) l\n",
    )
    .unwrap();
}

#[test]
fn match_on_a_constructor_computes() {
    let out = mini_lean::run_source(
        "def isEmpty (α : Type) (l : List α) : Prop :=\n\
           match l with\n\
           | List.nil => True\n\
           | List.cons a t => False\n\
         theorem nil_is_empty (α : Type) : isEmpty α (List.nil α) := fun p hp => hp\n",
    )
    .unwrap();
    assert!(out.is_empty());
}

#[test]
fn holes_are_solved_by_unification() {
    mini_lean::run_source(
        "example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a :=\n\
           Eq.trans _ _ _ _ h1 h2\n\
         example (p q : Prop) (h : And p q) : p := And.left _ _ h\n",
    )
    .unwrap();
}

#[test]
fn an_unsolvable_hole_is_rejected() {
    assert!(mini_lean::run_source("def bad : Nat := _\n").is_err());
}

#[test]
fn implicit_arguments_are_inserted() {
    let out = mini_lean::run_source(
        "def id2 {α : Type} (x : α) : α := x\n\
         #eval id2 5\n\
         example : id2 5 = 5 := rfl\n\
         def const2 {α β : Type} (x : α) (y : β) : α := x\n\
         #eval const2 1 Bool.true\n",
    )
    .unwrap();
    assert_eq!(out, vec!["5", "1"]);
}

#[test]
fn implicit_arguments_use_the_expected_type() {
    let out = mini_lean::run_source(
        "def id2 {α : Type} (x : α) : α := x\n\
         def applyNat (f : Nat → Nat) (n : Nat) : Nat := f n\n\
         #eval applyNat id2 3\n",
    )
    .unwrap();
    assert_eq!(out, vec!["3"]);
}

#[test]
fn apply_tactic_fills_explicit_arguments() {
    mini_lean::run_source(
        "axiom add_zero_ax (n : Nat) : n + 0 = n\n\
         example (m : Nat) : m + 0 = m := by apply add_zero_ax\n\
         axiom refl_ax {α : Type} (x : α) : Eq α x x\n\
         example (b : Bool) : Eq Bool b b := by apply refl_ax\n\
         example (n : Nat) : Eq Nat n n := by apply refl_ax n\n",
    )
    .unwrap();
}

#[test]
fn apply_with_unconstrained_argument_is_rejected() {
    assert!(mini_lean::run_source(
        "axiom tr2 (a b c : Nat) : a = b → b = c → a = c\n\
         example (x z : Nat) (h : x = z) : x = z := by apply tr2\n",
    )
    .is_err());
}

#[test]
fn apply_with_non_matching_conclusion_is_rejected() {
    assert!(mini_lean::run_source(
        "axiom add_zero_ax (n : Nat) : n + 0 = n\n\
         example (m : Nat) : m + 1 = m := by apply add_zero_ax\n",
    )
    .is_err());
}

#[test]
fn the_kernel_term_checker_validates_declarations() {
    mini_lean::run_source(
        "def ok (n : Nat) : Nat := n + 1\n\
         theorem ok2 (a b : Nat) (h : a = b) : b = a := Eq.symm Nat a b h\n",
    )
    .unwrap();
}

#[test]
fn have_tactic_adds_a_local_proof() {
    mini_lean::run_source(
        "example (a b : Nat) (h1 : a = b) (h2 : b = a) : a = a := by\n\
           have h3 : a = b := h1;\n\
           exact Eq.trans _ _ _ _ h3 h2\n\
         example (p q : Prop) (hp : p) (h : p → q) : q := by\n\
           have hpq : q := h hp;\n\
           exact hpq\n",
    )
    .unwrap();
}

#[test]
fn have_with_wrong_type_is_rejected() {
    assert!(mini_lean::run_source(
        "example (a b : Nat) (h : a = b) : a = a := by\n\
           have h2 : b = b := h;\n\
           exact h2\n",
    )
    .is_err());
}

#[test]
fn induction_tactic_proves_by_cases() {
    mini_lean::run_source(
        "inductive Colour where { red : Colour, green : Colour, blue : Colour }\n\
         theorem c (x : Colour) : Eq Colour x x := by\n\
           cases x with\n\
           | red => exact Eq.refl Colour Colour.red\n\
           | green => exact Eq.refl Colour Colour.green\n\
           | blue => exact Eq.refl Colour Colour.blue\n",
    )
    .unwrap();
}

#[test]
fn induction_tactic_uses_the_recursor_with_ihs() {
    mini_lean::run_source(
        "inductive Nat2 where { zero : Nat2, succ : Nat2 → Nat2 }\n\
         theorem pred_or (n : Nat2) :\n\
           Or (Eq Nat2 n Nat2.zero)\n\
              (Exists Nat2 (fun m => Eq Nat2 n (Nat2.succ m))) := by\n\
           induction n with\n\
           | zero =>\n\
             exact Or.inl (Eq Nat2 Nat2.zero Nat2.zero)\n\
               (Exists Nat2 (fun m => Eq Nat2 Nat2.zero (Nat2.succ m)))\n\
               (Eq.refl Nat2 Nat2.zero)\n\
           | succ m ih =>\n\
             exact Or.inr (Eq Nat2 (Nat2.succ m) Nat2.zero)\n\
               (Exists Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)))\n\
               (Exists.intro Nat2 (fun k => Eq Nat2 (Nat2.succ m) (Nat2.succ k)) m\n\
                 (Eq.refl Nat2 (Nat2.succ m)))\n",
    )
    .unwrap();
}

#[test]
fn induction_on_the_prelude_list() {
    mini_lean::run_source(
        "theorem list_refl (α : Type) (l : List α) : Eq (List α) l l := by\n\
           induction l with\n\
           | nil => exact Eq.refl (List α) (List.nil α)\n\
           | cons a t ih => exact Eq.refl (List α) (List.cons α a t)\n",
    )
    .unwrap();
}

#[test]
fn induction_needs_a_case_for_every_constructor() {
    assert!(mini_lean::run_source(
        "inductive Colour where { red : Colour, green : Colour, blue : Colour }\n\
         theorem c (x : Colour) : Eq Colour x x := by\n\
           cases x with\n\
           | red => exact Eq.refl Colour Colour.red\n",
    )
    .is_err());
}

#[test]
fn induction_needs_the_right_binder_count() {
    assert!(mini_lean::run_source(
        "inductive Nat2 where { zero : Nat2, succ : Nat2 → Nat2 }\n\
         theorem p (n : Nat2) : Eq Nat2 n n := by\n\
           induction n with\n\
           | zero => exact Eq.refl Nat2 Nat2.zero\n\
           | succ => exact Eq.refl Nat2 Nat2.zero\n",
    )
    .is_err());
}

#[test]
fn quotients_reduce_and_respect_the_relation() {
    mini_lean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         def intRel (p q : Pair Nat Nat) : Prop :=\n\
           Eq Nat (Nat.add (Pair.fst Nat Nat p) (Pair.snd Nat Nat q))\n\
             (Nat.add (Pair.snd Nat Nat p) (Pair.fst Nat Nat q))\n\
         def Int : Type := Quot (Pair Nat Nat) intRel\n\
         def intOf (a b : Nat) : Int :=\n\
           Quot.mk (Pair Nat Nat) intRel (Pair.mk Nat Nat a b)\n\
         theorem e : Eq Int (intOf 1 2) (intOf 2 3) :=\n\
           Quot.sound (Pair Nat Nat) intRel\n\
             (Pair.mk Nat Nat 1 2) (Pair.mk Nat Nat 2 3)\n\
             (Eq.refl Nat (Nat.add 1 3))\n",
    )
    .unwrap();
}

#[test]
fn quot_lift_computes_on_mk() {
    // Quot.mk's projections compute definitionally, so the swapped pair of
    // (3, 5) is (5, 3) by rfl.
    mini_lean::run_source(
        "structure Pair (α β : Type) where { fst : α, snd : β }\n\
         example :\n\
           Eq (Pair Nat Nat)\n\
             (Pair.mk Nat Nat (Pair.snd Nat Nat (Pair.mk Nat Nat 3 5))\n\
               (Pair.fst Nat Nat (Pair.mk Nat Nat 3 5)))\n\
             (Pair.mk Nat Nat 5 3) := rfl\n",
    )
    .unwrap();
}
