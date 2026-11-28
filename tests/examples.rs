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
