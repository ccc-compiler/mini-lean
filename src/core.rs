use std::collections::HashMap;
use std::rc::Rc;

use crate::error::{Error, Result};

pub type Level = u32;
pub type RTerm = Rc<Term>;
pub type Val = Rc<Value>;

#[derive(Debug)]
pub enum Term {
    Sort(Level),
    Var(u32),
    /// A Pi type; the flag marks an implicit binder.
    Pi(RTerm, RTerm, bool),
    Lam(RTerm),
    App(RTerm, RTerm),
    Let(RTerm, RTerm),
    Const(usize),
    Lit(u64),
    /// An elaboration-time metavariable.  It must be solved (and zonked away)
    /// before a term is stored in the environment.
    Meta(usize),
}

pub fn t_sort(l: Level) -> RTerm {
    Rc::new(Term::Sort(l))
}
pub fn t_var(i: u32) -> RTerm {
    Rc::new(Term::Var(i))
}
pub fn t_pi(a: RTerm, b: RTerm) -> RTerm {
    Rc::new(Term::Pi(a, b, false))
}

pub fn t_pi_impl(a: RTerm, b: RTerm) -> RTerm {
    Rc::new(Term::Pi(a, b, true))
}

pub fn t_meta(i: usize) -> RTerm {
    Rc::new(Term::Meta(i))
}
pub fn t_lam(b: RTerm) -> RTerm {
    Rc::new(Term::Lam(b))
}
pub fn t_app(f: RTerm, x: RTerm) -> RTerm {
    Rc::new(Term::App(f, x))
}
pub fn t_let(v: RTerm, b: RTerm) -> RTerm {
    Rc::new(Term::Let(v, b))
}
pub fn t_const(c: usize) -> RTerm {
    Rc::new(Term::Const(c))
}
pub fn t_lit(n: u64) -> RTerm {
    Rc::new(Term::Lit(n))
}

#[derive(Debug)]
pub enum Value {
    Sort(Level),
    Pi(Val, Closure, bool),
    Lam(Closure),
    Nat(u64),
    /// An inductive type applied to its parameters.
    Induct(usize, Vec<Val>),
    /// A constructor applied to all of its arguments (parameters first).
    Ctor(usize, usize, Vec<Val>),
    /// An elaboration-time metavariable.
    Meta(usize),
    /// The quotient type `Quot α r`.
    QuotType(Val, Val),
    /// `Quot.mk α r a`.
    QuotMk(Val, Val, Val),
    Neutral(Neutral),
}

#[derive(Clone, Debug)]
pub struct Closure {
    pub env: Env,
    pub body: RTerm,
}

#[derive(Clone, Debug)]
pub enum Neutral {
    Var(usize),
    App(Rc<Neutral>, Val),
    Const(usize, Vec<Val>),
}

#[derive(Clone, Debug)]
pub struct Env(Option<Rc<EnvNode>>);

#[derive(Debug)]
struct EnvNode {
    prev: Env,
    val: Val,
    len: usize,
}

impl Default for Env {
    fn default() -> Self {
        Env::new()
    }
}

impl Env {
    pub fn new() -> Env {
        Env(None)
    }
    pub fn len(&self) -> usize {
        self.0.as_ref().map_or(0, |n| n.len)
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
    pub fn extend(&self, v: Val) -> Env {
        Env(Some(Rc::new(EnvNode {
            prev: self.clone(),
            val: v,
            len: self.len() + 1,
        })))
    }
    pub fn get(&self, idx: u32) -> Val {
        let mut cur = &self.0;
        let mut i = idx as usize;
        loop {
            match cur {
                Some(node) => {
                    if i == 0 {
                        return node.val.clone();
                    }
                    i -= 1;
                    cur = &node.prev.0;
                }
                None => panic!("de Bruijn index {} out of range", idx),
            }
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Builtin {
    NatAdd,
    NatMul,
    NatSub,
    NatDiv,
    NatPow,
    NatSucc,
    NatBeq,
}

/// Description of one constructor of an inductive type.
#[derive(Clone, Debug)]
pub struct CtorInfo {
    /// Name of the constructor, without the type's namespace.
    pub name: String,
    /// Number of arguments, not counting the parameters of the type.
    pub arity: usize,
    /// Index of the recursive argument, if the constructor has one.
    pub rec_index: Option<usize>,
}

/// Static information about an inductive type.
#[derive(Clone, Debug)]
pub struct InductiveData {
    /// Number of parameters of the type former.
    pub params: usize,
    pub ctors: Vec<CtorInfo>,
}

#[derive(Debug)]
pub enum ConstKind {
    Def(RTerm),
    Axiom,
    Builtin(Builtin),
    /// The type former of an inductive type.
    Inductive(InductiveData),
    /// A constructor of an inductive type.
    Constructor(InductiveData, usize),
    /// The recursor of an inductive type; `level` is the universe of the
    /// motive (`0` for `Prop`, `1` for `Type`).
    Recursor(InductiveData, Level),
    /// The quotient type former and its computational constants.  Their types
    /// are declared in the prelude; the kernel supplies the reduction.
    QuotType,
    QuotMk,
    QuotLift,
    QuotInd,
}

#[derive(Debug)]
pub struct ConstDef {
    pub name: String,
    pub ty: RTerm,
    pub kind: ConstKind,
    pub arity: usize,
    /// Section variables that are automatically applied when this constant is
    /// used inside the same section. This is a lightweight stand-in for Lean's
    /// auto-bound section variables.
    pub auto_vars: Vec<String>,
}

#[derive(Debug)]
pub struct Global {
    pub consts: Vec<ConstDef>,
    pub names: HashMap<String, usize>,
    pub nat: usize,
    pub bool_ty: usize,
    pub btrue: usize,
    pub bfalse: usize,
    pub eq: usize,
    pub eq_refl: usize,
    pub eq_symm: usize,
    pub eq_trans: usize,
    pub eq_rec: usize,
    pub nat_add: usize,
    pub nat_mul: usize,
    pub nat_sub: usize,
    pub nat_div: usize,
    pub nat_pow: usize,
    pub nat_succ: usize,
    pub nat_beq: usize,
    pub quot_ty: usize,
    pub quot_mk: usize,
    pub quot_lift: usize,
    pub quot_ind: usize,
}

impl Default for Global {
    fn default() -> Self {
        Global::new()
    }
}

impl Global {
    pub fn new() -> Global {
        let mut g = Global {
            consts: Vec::new(),
            names: HashMap::new(),
            nat: 0,
            bool_ty: 0,
            btrue: 0,
            bfalse: 0,
            eq: 0,
            eq_refl: 0,
            eq_symm: 0,
            eq_trans: 0,
            eq_rec: 0,
            nat_add: 0,
            nat_mul: 0,
            nat_sub: 0,
            nat_div: 0,
            nat_pow: 0,
            nat_succ: 0,
            nat_beq: 0,
            quot_ty: 0,
            quot_mk: 0,
            quot_lift: 0,
            quot_ind: 0,
        };

        let nat = g.add("Nat", t_sort(1), ConstKind::Axiom, 0);
        g.nat = nat;
        let bool_ty = g.add("Bool", t_sort(1), ConstKind::Axiom, 0);
        g.bool_ty = bool_ty;
        let btrue = g.add("Bool.true", t_const(bool_ty), ConstKind::Axiom, 0);
        g.btrue = btrue;
        let bfalse = g.add("Bool.false", t_const(bool_ty), ConstKind::Axiom, 0);
        g.bfalse = bfalse;

        // Eq : (α : Type) → α → α → Prop
        let eq_ty = t_pi(t_sort(1), t_pi(t_var(0), t_pi(t_var(1), t_sort(0))));
        let eq = g.add("Eq", eq_ty, ConstKind::Axiom, 0);
        g.eq = eq;

        // Eq.refl : (α : Type) → (a : α) → Eq α a a
        let refl_ty = t_pi(
            t_sort(1),
            t_pi(
                t_var(0),
                t_app(t_app(t_app(t_const(eq), t_var(1)), t_var(0)), t_var(0)),
            ),
        );
        let eq_refl = g.add("Eq.refl", refl_ty, ConstKind::Axiom, 0);
        g.eq_refl = eq_refl;

        // Eq.symm : (α : Type) → (a b : α) → Eq α a b → Eq α b a
        let eq_symm_ty = t_pi(
            t_sort(1),
            t_pi(
                t_var(0),
                t_pi(
                    t_var(1),
                    t_pi(
                        t_app(t_app(t_app(t_const(eq), t_var(2)), t_var(1)), t_var(0)),
                        t_app(t_app(t_app(t_const(eq), t_var(3)), t_var(1)), t_var(2)),
                    ),
                ),
            ),
        );
        let eq_symm = g.add("Eq.symm", eq_symm_ty, ConstKind::Axiom, 0);
        g.eq_symm = eq_symm;

        // Eq.trans : (α : Type) → (a b c : α) →
        //            Eq α a b → Eq α b c → Eq α a c
        let eq_trans_ty = t_pi(
            t_sort(1),
            t_pi(
                t_var(0),
                t_pi(
                    t_var(1),
                    t_pi(
                        t_var(2),
                        t_pi(
                            t_app(t_app(t_app(t_const(eq), t_var(3)), t_var(2)), t_var(1)),
                            t_pi(
                                t_app(t_app(t_app(t_const(eq), t_var(4)), t_var(2)), t_var(1)),
                                t_app(t_app(t_app(t_const(eq), t_var(5)), t_var(4)), t_var(2)),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let eq_trans = g.add("Eq.trans", eq_trans_ty, ConstKind::Axiom, 0);
        g.eq_trans = eq_trans;

        // Eq.rec : (α : Type) → (m : α → Prop) → (a b : α) →
        //          m a → Eq α a b → m b
        let eq_rec_ty = t_pi(
            t_sort(1),
            t_pi(
                t_pi(t_var(0), t_sort(0)),
                t_pi(
                    t_var(1),
                    t_pi(
                        t_var(2),
                        t_pi(
                            t_app(t_var(2), t_var(1)),
                            t_pi(
                                t_app(t_app(t_app(t_const(eq), t_var(4)), t_var(2)), t_var(1)),
                                t_app(t_var(4), t_var(2)),
                            ),
                        ),
                    ),
                ),
            ),
        );
        let eq_rec = g.add("Eq.rec", eq_rec_ty, ConstKind::Axiom, 0);
        g.eq_rec = eq_rec;

        let nn = t_const(nat);
        let mk_bin = |g: &mut Global, name: &str, b: Builtin| -> usize {
            let ty = t_pi(nn.clone(), t_pi(nn.clone(), nn.clone()));
            g.add(name, ty, ConstKind::Builtin(b), 2)
        };
        let id = mk_bin(&mut g, "Nat.add", Builtin::NatAdd);
        g.nat_add = id;
        let id = mk_bin(&mut g, "Nat.mul", Builtin::NatMul);
        g.nat_mul = id;
        let id = mk_bin(&mut g, "Nat.sub", Builtin::NatSub);
        g.nat_sub = id;
        let id = mk_bin(&mut g, "Nat.div", Builtin::NatDiv);
        g.nat_div = id;
        let id = mk_bin(&mut g, "Nat.pow", Builtin::NatPow);
        g.nat_pow = id;

        let succ_ty = t_pi(nn.clone(), nn.clone());
        let id = g.add("Nat.succ", succ_ty, ConstKind::Builtin(Builtin::NatSucc), 1);
        g.nat_succ = id;
        let beq_ty = t_pi(nn.clone(), t_pi(nn.clone(), t_const(bool_ty)));
        let id = g.add("Nat.beq", beq_ty, ConstKind::Builtin(Builtin::NatBeq), 2);
        g.nat_beq = id;

        g
    }

    fn add(&mut self, name: &str, ty: RTerm, kind: ConstKind, arity: usize) -> usize {
        self.add_full(name, ty, kind, arity, Vec::new())
    }

    fn add_full(
        &mut self,
        name: &str,
        ty: RTerm,
        kind: ConstKind,
        arity: usize,
        auto_vars: Vec<String>,
    ) -> usize {
        let id = self.consts.len();
        self.names.insert(name.to_string(), id);
        self.consts.push(ConstDef {
            name: name.to_string(),
            ty,
            kind,
            arity,
            auto_vars,
        });
        id
    }

    pub fn add_def(
        &mut self,
        name: &str,
        ty: RTerm,
        body: RTerm,
        auto_vars: Vec<String>,
    ) -> Result<usize> {
        if self.names.contains_key(name) {
            return Err(Error::msg(format!("`{}` has already been declared", name)));
        }
        Ok(self.add_full(name, ty, ConstKind::Def(body), 0, auto_vars))
    }

    /// Declare a constant with an explicit kind (used for inductive types).
    pub fn add_const(
        &mut self,
        name: &str,
        ty: RTerm,
        kind: ConstKind,
        auto_vars: Vec<String>,
    ) -> Result<usize> {
        if self.names.contains_key(name) {
            return Err(Error::msg(format!("`{}` has already been declared", name)));
        }
        Ok(self.add_full(name, ty, kind, 0, auto_vars))
    }

    pub fn add_axiom(&mut self, name: &str, ty: RTerm, auto_vars: Vec<String>) -> Result<usize> {
        if self.names.contains_key(name) {
            return Err(Error::msg(format!("`{}` has already been declared", name)));
        }
        Ok(self.add_full(name, ty, ConstKind::Axiom, 0, auto_vars))
    }

    /// Turn the prelude's `Quot` axioms into kernel constants with
    /// computational behaviour.  Their types stay as elaborated; only the
    /// reduction is supplied here.
    pub fn install_quot(&mut self) {
        for (name, kind) in [
            ("Quot", ConstKind::QuotType),
            ("Quot.mk", ConstKind::QuotMk),
            ("Quot.lift", ConstKind::QuotLift),
            ("Quot.ind", ConstKind::QuotInd),
        ] {
            let Some(&id) = self.names.get(name) else {
                continue;
            };
            self.consts[id].kind = kind;
        }
        self.quot_ty = *self.names.get("Quot").unwrap_or(&0);
        self.quot_mk = *self.names.get("Quot.mk").unwrap_or(&0);
        self.quot_lift = *self.names.get("Quot.lift").unwrap_or(&0);
        self.quot_ind = *self.names.get("Quot.ind").unwrap_or(&0);
    }

    pub fn const_type(&self, id: usize) -> Val {
        eval(self, &Env::new(), &self.consts[id].ty)
    }
}

/// Lift the free variables of `t` with de Bruijn index >= `cutoff` by `d`.
///
/// Use this to embed a term living in a context of length `cutoff` into a
/// context that is `d` binders deeper.
pub fn lift(t: &RTerm, d: u32, cutoff: u32) -> RTerm {
    match &**t {
        Term::Sort(l) => t_sort(*l),
        Term::Var(i) => {
            if *i >= cutoff {
                t_var(i + d)
            } else {
                t_var(*i)
            }
        }
        Term::Pi(a, b, imp) => Rc::new(Term::Pi(lift(a, d, cutoff), lift(b, d, cutoff + 1), *imp)),
        Term::Lam(b) => t_lam(lift(b, d, cutoff + 1)),
        Term::App(f, x) => t_app(lift(f, d, cutoff), lift(x, d, cutoff)),
        Term::Let(v, b) => t_let(lift(v, d, cutoff), lift(b, d, cutoff + 1)),
        Term::Const(c) => t_const(*c),
        Term::Lit(n) => t_lit(*n),
        Term::Meta(i) => t_meta(*i),
    }
}

/// Shift every *free* de Bruijn index of `t` by `d` (bound variables are
/// protected by the recursion).
pub fn shift(t: &RTerm, d: u32) -> RTerm {
    lift(t, d, 0)
}

pub fn eval(g: &Global, env: &Env, t: &Term) -> Val {
    match t {
        Term::Sort(l) => Rc::new(Value::Sort(*l)),
        Term::Var(i) => env.get(*i),
        Term::Pi(a, b, imp) => Rc::new(Value::Pi(
            eval(g, env, a),
            Closure {
                env: env.clone(),
                body: b.clone(),
            },
            *imp,
        )),
        Term::Lam(b) => Rc::new(Value::Lam(Closure {
            env: env.clone(),
            body: b.clone(),
        })),
        Term::App(f, x) => apply(g, eval(g, env, f), eval(g, env, x)),
        Term::Let(v, b) => {
            let vv = eval(g, env, v);
            eval(g, &env.extend(vv), b)
        }
        Term::Const(c) => eval_const(g, *c, Vec::new()),
        Term::Lit(n) => Rc::new(Value::Nat(*n)),
        Term::Meta(i) => Rc::new(Value::Meta(*i)),
    }
}

pub fn apply(g: &Global, f: Val, x: Val) -> Val {
    match &*f {
        Value::Lam(cl) => eval(g, &cl.env.extend(x), &cl.body),
        Value::Induct(id, params) => {
            let mut args = params.clone();
            args.push(x);
            eval_const(g, *id, args)
        }
        Value::Neutral(n) => match n {
            Neutral::Const(c, args) => {
                let mut new_args = args.clone();
                new_args.push(x);
                eval_const(g, *c, new_args)
            }
            _ => Rc::new(Value::Neutral(Neutral::App(Rc::new((*n).clone()), x))),
        },
        _ => panic!("attempted to apply a non-function value"),
    }
}

pub fn apply_closure(g: &Global, cl: &Closure, v: Val) -> Val {
    eval(g, &cl.env.extend(v), &cl.body)
}

fn eval_const(g: &Global, id: usize, args: Vec<Val>) -> Val {
    let def = &g.consts[id];
    match &def.kind {
        ConstKind::Def(body) => {
            let mut v = eval(g, &Env::new(), body);
            for a in &args {
                v = apply(g, v, a.clone());
            }
            v
        }
        ConstKind::Axiom => Rc::new(Value::Neutral(Neutral::Const(id, args))),
        ConstKind::Inductive(_) => Rc::new(Value::Induct(id, args)),
        ConstKind::Constructor(data, index) => {
            let total = data.params + data.ctors[*index].arity;
            if args.len() == total {
                Rc::new(Value::Ctor(id, *index, args))
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::Recursor(data, _level) => {
            let total = data.params + data.ctors.len() + 2;
            if args.len() == total {
                reduce_recursor(g, id, data, &args)
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::QuotType => {
            if args.len() == 2 {
                Rc::new(Value::QuotType(args[0].clone(), args[1].clone()))
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::QuotMk => {
            if args.len() == 3 {
                Rc::new(Value::QuotMk(
                    args[0].clone(),
                    args[1].clone(),
                    args[2].clone(),
                ))
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::QuotLift => {
            if args.len() == 6 {
                reduce_quot_lift(g, &args)
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::QuotInd => {
            if args.len() == 5 {
                reduce_quot_ind(g, &args)
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
        ConstKind::Builtin(_) => {
            if args.len() == def.arity {
                reduce_builtin(g, id, &args)
            } else {
                Rc::new(Value::Neutral(Neutral::Const(id, args)))
            }
        }
    }
}

/// `Quot.lift α β r f h (Quot.mk α r a)` reduces to `f a`.
fn reduce_quot_lift(g: &Global, args: &[Val]) -> Val {
    let stuck = || Rc::new(Value::Neutral(Neutral::Const(g.quot_lift, args.to_vec())));
    let Value::QuotMk(_, _, a) = &*args[5] else {
        return stuck();
    };
    let f = args[3].clone();
    apply(g, f, a.clone())
}

/// `Quot.ind α r m h (Quot.mk α r a)` reduces to `h a`.
fn reduce_quot_ind(g: &Global, args: &[Val]) -> Val {
    let stuck = || Rc::new(Value::Neutral(Neutral::Const(g.quot_ind, args.to_vec())));
    let Value::QuotMk(_, _, a) = &*args[4] else {
        return stuck();
    };
    let h = args[3].clone();
    apply(g, h, a.clone())
}

/// Reduce an applied recursor when the scrutinee is a constructor value.
///
/// The recursor takes the parameters, the motive, one branch per constructor
/// and finally the scrutinee.  Applying it to `c a_1 .. a_n` reduces to the
/// matching branch applied to `a_1 .. a_n` and the induction hypothesis.
fn reduce_recursor(g: &Global, id: usize, data: &InductiveData, args: &[Val]) -> Val {
    let stuck = || Rc::new(Value::Neutral(Neutral::Const(id, args.to_vec())));
    let p = data.params;
    let branches = &args[p + 1..p + 1 + data.ctors.len()];
    let scrutinee = &args[p + 1 + data.ctors.len()];
    let Value::Ctor(_, index, ctor_args) = &**scrutinee else {
        return stuck();
    };
    let info = &data.ctors[*index];
    let ctor_args = &ctor_args[p..];
    let branch = branches[*index].clone();
    let mut v = branch;
    for a in ctor_args {
        v = apply(g, v, a.clone());
    }
    if let Some(rec_index) = info.rec_index {
        let mut call: Vec<Val> = args[..p + 1 + data.ctors.len()].to_vec();
        call.push(ctor_args[rec_index].clone());
        let ih = eval_const(g, id, call);
        v = apply(g, v, ih);
    }
    v
}

fn reduce_builtin(g: &Global, id: usize, args: &[Val]) -> Val {
    let b = match &g.consts[id].kind {
        ConstKind::Builtin(b) => *b,
        _ => unreachable!(),
    };
    let stuck = || Rc::new(Value::Neutral(Neutral::Const(id, args.to_vec())));
    match b {
        Builtin::NatAdd => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => Rc::new(Value::Nat(a.wrapping_add(*c))),
            _ => stuck(),
        },
        Builtin::NatMul => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => Rc::new(Value::Nat(a.wrapping_mul(*c))),
            _ => stuck(),
        },
        Builtin::NatSub => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => Rc::new(Value::Nat(a.saturating_sub(*c))),
            _ => stuck(),
        },
        Builtin::NatDiv => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => {
                if *c == 0 {
                    Rc::new(Value::Nat(0))
                } else {
                    Rc::new(Value::Nat(a / c))
                }
            }
            _ => stuck(),
        },
        Builtin::NatPow => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => {
                Rc::new(Value::Nat(a.wrapping_pow((*c).min(u32::MAX as u64) as u32)))
            }
            _ => stuck(),
        },
        Builtin::NatSucc => match &*args[0] {
            Value::Nat(a) => Rc::new(Value::Nat(a.wrapping_add(1))),
            _ => stuck(),
        },
        Builtin::NatBeq => match (&*args[0], &*args[1]) {
            (Value::Nat(a), Value::Nat(c)) => {
                let t = if a == c { g.btrue } else { g.bfalse };
                Rc::new(Value::Neutral(Neutral::Const(t, Vec::new())))
            }
            _ => stuck(),
        },
    }
}

pub fn quote(g: &Global, depth: usize, v: &Val) -> RTerm {
    match &**v {
        Value::Sort(l) => t_sort(*l),
        Value::Nat(n) => t_lit(*n),
        Value::Pi(dom, cl, imp) => {
            let fresh = Rc::new(Value::Neutral(Neutral::Var(depth)));
            let body = apply_closure(g, cl, fresh);
            let t = t_pi(quote(g, depth, dom), quote(g, depth + 1, &body));
            if *imp {
                t_pi_impl(quote(g, depth, dom), quote(g, depth + 1, &body))
            } else {
                t
            }
        }
        Value::Lam(cl) => {
            let fresh = Rc::new(Value::Neutral(Neutral::Var(depth)));
            let body = apply_closure(g, cl, fresh);
            t_lam(quote(g, depth + 1, &body))
        }
        Value::Meta(i) => t_meta(*i),
        Value::QuotType(a, r) => t_app(
            t_app(t_const(g.quot_ty), quote(g, depth, a)),
            quote(g, depth, r),
        ),
        Value::QuotMk(alpha, r, a) => t_app(
            t_app(
                t_app(t_const(g.quot_mk), quote(g, depth, alpha)),
                quote(g, depth, r),
            ),
            quote(g, depth, a),
        ),
        Value::Induct(id, params) => {
            let mut t = t_const(*id);
            for a in params {
                t = t_app(t, quote(g, depth, a));
            }
            t
        }
        Value::Ctor(id, _, args) => {
            let mut t = t_const(*id);
            for a in args {
                t = t_app(t, quote(g, depth, a));
            }
            t
        }
        Value::Neutral(n) => quote_neutral(g, depth, n),
    }
}

fn quote_neutral(g: &Global, depth: usize, n: &Neutral) -> RTerm {
    match n {
        Neutral::Var(level) => {
            debug_assert!(*level < depth, "quoting a free variable");
            t_var((depth - 1 - *level) as u32)
        }
        Neutral::App(f, x) => t_app(quote_neutral(g, depth, f), quote(g, depth, x)),
        Neutral::Const(c, args) => {
            let mut t = t_const(*c);
            for a in args {
                t = t_app(t, quote(g, depth, a));
            }
            t
        }
    }
}

/// The state of an elaboration-time metavariable.
#[derive(Clone, Debug)]
pub struct MetaEntry {
    /// The type of the metavariable, when it is known.
    pub ty: Option<Val>,
    /// The solution, once unification has assigned one.
    pub solution: Option<Val>,
}

impl MetaEntry {
    pub fn new(ty: Option<Val>) -> MetaEntry {
        MetaEntry { ty, solution: None }
    }
}

pub struct ConvCtx<'m> {
    pub next: usize,
    /// Metavariable solutions.  `None` when comparing values that cannot
    /// contain metavariables (e.g. inside quotation).
    pub metas: Option<&'m mut Vec<MetaEntry>>,
}

impl<'m> ConvCtx<'m> {
    pub fn without_metas(next: usize) -> ConvCtx<'m> {
        ConvCtx { next, metas: None }
    }
}

pub fn conv(g: &Global, c: &mut ConvCtx, a: &Val, b: &Val) -> bool {
    match (&**a, &**b) {
        (Value::Sort(x), Value::Sort(y)) => x == y,
        (Value::Nat(x), Value::Nat(y)) => x == y,
        (Value::Pi(d1, c1, _), Value::Pi(d2, c2, _)) => {
            if !conv(g, c, d1, d2) {
                return false;
            }
            let lvl = c.next;
            c.next += 1;
            let v = Rc::new(Value::Neutral(Neutral::Var(lvl)));
            conv(
                g,
                c,
                &apply_closure(g, c1, v.clone()),
                &apply_closure(g, c2, v),
            )
        }
        (Value::Lam(c1), Value::Lam(c2)) => {
            let lvl = c.next;
            c.next += 1;
            let v = Rc::new(Value::Neutral(Neutral::Var(lvl)));
            conv(
                g,
                c,
                &apply_closure(g, c1, v.clone()),
                &apply_closure(g, c2, v),
            )
        }
        (Value::Induct(i1, p1), Value::Induct(i2, p2)) => {
            i1 == i2 && p1.iter().zip(p2.iter()).all(|(a, b)| conv(g, c, a, b))
        }
        (Value::Ctor(id1, i1, a1), Value::Ctor(id2, i2, a2)) => {
            id1 == id2 && i1 == i2 && a1.iter().zip(a2.iter()).all(|(a, b)| conv(g, c, a, b))
        }
        (Value::QuotType(a1, r1), Value::QuotType(a2, r2)) => {
            conv(g, c, a1, a2) && conv(g, c, r1, r2)
        }
        (Value::QuotMk(a1, r1, x1), Value::QuotMk(a2, r2, x2)) => {
            conv(g, c, a1, a2) && conv(g, c, r1, r2) && conv(g, c, x1, x2)
        }
        (Value::Neutral(n1), Value::Neutral(n2)) => conv_neutral(g, c, n1, n2),
        (Value::Meta(i), _) => solve_meta(g, c, *i, b),
        (_, Value::Meta(j)) => solve_meta(g, c, *j, a),
        _ => false,
    }
}

/// Assign a metavariable, or compare against its existing solution.
fn solve_meta(g: &Global, c: &mut ConvCtx, i: usize, v: &Val) -> bool {
    let Some(metas) = c.metas.as_deref_mut() else {
        return false;
    };
    if let Some(sol) = metas[i].solution.clone() {
        return conv(g, c, &sol, v);
    }
    if meta_occurs(i, g, v) {
        return false;
    }
    metas[i].solution = Some(v.clone());
    true
}

/// Does metavariable `i` occur in `v`?
fn meta_occurs(i: usize, g: &Global, v: &Val) -> bool {
    match &**v {
        Value::Meta(j) => *j == i,
        Value::Sort(_) | Value::Nat(_) => false,
        Value::QuotType(a, r) => meta_occurs(i, g, a) || meta_occurs(i, g, r),
        Value::QuotMk(a, r, x) => {
            meta_occurs(i, g, a) || meta_occurs(i, g, r) || meta_occurs(i, g, x)
        }
        Value::Neutral(n) => meta_occurs_neutral(i, g, n),
        Value::Induct(_, params) => params.iter().any(|a| meta_occurs(i, g, a)),
        Value::Ctor(_, _, args) => args.iter().any(|a| meta_occurs(i, g, a)),
        Value::Pi(dom, cl, _) => {
            if meta_occurs(i, g, dom) {
                return true;
            }
            let f = Rc::new(Value::Neutral(Neutral::Var(1_000_000_000)));
            let body = apply_closure(g, cl, f);
            meta_occurs(i, g, &body)
        }
        Value::Lam(cl) => {
            let f = Rc::new(Value::Neutral(Neutral::Var(1_000_000_000)));
            let body = apply_closure(g, cl, f);
            meta_occurs(i, g, &body)
        }
    }
}

fn meta_occurs_neutral(i: usize, g: &Global, n: &Neutral) -> bool {
    match n {
        Neutral::Var(_) => false,
        Neutral::App(f, x) => meta_occurs_neutral(i, g, f) || meta_occurs(i, g, x),
        Neutral::Const(_, args) => args.iter().any(|a| meta_occurs(i, g, a)),
    }
}

fn conv_neutral(g: &Global, c: &mut ConvCtx, a: &Neutral, b: &Neutral) -> bool {
    match (a, b) {
        (Neutral::Var(x), Neutral::Var(y)) => x == y,
        (Neutral::App(f1, x1), Neutral::App(f2, x2)) => {
            conv_neutral(g, c, f1, f2) && conv(g, c, x1, x2)
        }
        (Neutral::Const(c1, args1), Neutral::Const(c2, args2)) => {
            c1 == c2
                && args1.len() == args2.len()
                && args1
                    .iter()
                    .zip(args2.iter())
                    .all(|(a, b)| conv(g, c, a, b))
        }
        _ => false,
    }
}

pub fn sort_level(v: &Val) -> Option<Level> {
    match &**v {
        Value::Sort(l) => Some(*l),
        _ => None,
    }
}

/// Quote `v` while replacing every sub-value that is definitionally equal to
/// `target` with a fresh variable at `target_level`.  The returned term lives
/// under one extra binder (the abstraction variable), so callers should wrap
/// it in a `Lam`.  `found` is set when at least one occurrence was replaced.
pub fn quote_abstract(
    g: &Global,
    depth: usize,
    v: &Val,
    target: &Val,
    target_level: usize,
    found: &mut bool,
) -> RTerm {
    let mut cc = ConvCtx::without_metas(1_000_000_000);
    if conv(g, &mut cc, target, v) {
        *found = true;
        return t_var((depth - 1 - target_level) as u32);
    }
    match &**v {
        Value::Sort(l) => t_sort(*l),
        Value::Nat(n) => t_lit(*n),
        Value::Pi(dom, cl, imp) => {
            let fresh = Rc::new(Value::Neutral(Neutral::Var(depth)));
            let body = apply_closure(g, cl, fresh);
            let t = t_pi(
                quote_abstract(g, depth, dom, target, target_level, found),
                quote_abstract(g, depth + 1, &body, target, target_level, found),
            );
            if *imp {
                t_pi_impl(
                    quote_abstract(g, depth, dom, target, target_level, found),
                    quote_abstract(g, depth + 1, &body, target, target_level, found),
                )
            } else {
                t
            }
        }
        Value::Lam(cl) => {
            let fresh = Rc::new(Value::Neutral(Neutral::Var(depth)));
            let body = apply_closure(g, cl, fresh);
            t_lam(quote_abstract(
                g,
                depth + 1,
                &body,
                target,
                target_level,
                found,
            ))
        }
        Value::Meta(i) => t_meta(*i),
        Value::QuotType(a, r) => t_app(
            t_app(
                t_const(g.quot_ty),
                quote_abstract(g, depth, a, target, target_level, found),
            ),
            quote_abstract(g, depth, r, target, target_level, found),
        ),
        Value::QuotMk(alpha, r, a) => t_app(
            t_app(
                t_app(
                    t_const(g.quot_mk),
                    quote_abstract(g, depth, alpha, target, target_level, found),
                ),
                quote_abstract(g, depth, r, target, target_level, found),
            ),
            quote_abstract(g, depth, a, target, target_level, found),
        ),
        Value::Induct(id, params) => {
            let mut t = t_const(*id);
            for a in params {
                t = t_app(t, quote_abstract(g, depth, a, target, target_level, found));
            }
            t
        }
        Value::Ctor(id, _, args) => {
            let mut t = t_const(*id);
            for a in args {
                t = t_app(t, quote_abstract(g, depth, a, target, target_level, found));
            }
            t
        }
        Value::Neutral(n) => quote_abstract_neutral(g, depth, n, target, target_level, found),
    }
}

fn quote_abstract_neutral(
    g: &Global,
    depth: usize,
    n: &Neutral,
    target: &Val,
    target_level: usize,
    found: &mut bool,
) -> RTerm {
    match n {
        Neutral::Var(level) => {
            debug_assert!(*level < depth, "quoting a free variable");
            t_var((depth - 1 - *level) as u32)
        }
        Neutral::App(f, x) => {
            let fv = Rc::new(Value::Neutral((**f).clone()));
            t_app(
                quote_abstract(g, depth, &fv, target, target_level, found),
                quote_abstract(g, depth, x, target, target_level, found),
            )
        }
        Neutral::Const(c, args) => {
            let mut t = t_const(*c);
            for a in args {
                t = t_app(t, quote_abstract(g, depth, a, target, target_level, found));
            }
            t
        }
    }
}
