use std::rc::Rc;

use crate::ast::*;
use crate::core::*;
use crate::error::{Error, Result};
use crate::pretty::pp_value;

#[derive(Clone)]
pub struct Binding {
    pub name: String,
    pub ty: Val,
    pub value: Option<Val>,
}

struct RewriteInfo {
    alpha: RTerm,
    motive: RTerm,
    source: RTerm,
    target: RTerm,
    eq: RTerm,
}

pub struct Elab<'g> {
    pub g: &'g Global,
    pub ctx: Vec<Binding>,
    /// Elaboration-time metavariables, in creation order.
    pub metas: Vec<MetaEntry>,
    /// The universe of the type currently being checked, when known.  It is
    /// used to pick the right recursor when compiling a `match`.
    pub universe: Option<Level>,
}

impl<'g> Elab<'g> {
    pub fn new(g: &'g Global) -> Elab<'g> {
        Elab {
            g,
            ctx: Vec::new(),
            metas: Vec::new(),
            universe: None,
        }
    }

    fn env(&self) -> Env {
        let mut env = Env::new();
        for (i, b) in self.ctx.iter().enumerate() {
            let v = match &b.value {
                Some(v) => v.clone(),
                None => Rc::new(Value::Neutral(Neutral::Var(i))),
            };
            env = env.extend(v);
        }
        env
    }

    fn eval(&self, t: &RTerm) -> Val {
        eval(self.g, &self.env(), t)
    }

    pub fn eval_term(&self, t: &RTerm) -> Val {
        self.eval(t)
    }

    fn push(&mut self, name: Option<String>, ty: Val, value: Option<Val>) {
        let name = name.unwrap_or_else(|| format!("#{}", self.ctx.len()));
        self.ctx.push(Binding { name, ty, value });
    }

    fn pop_to(&mut self, n: usize) {
        self.ctx.truncate(n);
    }

    fn lookup(&self, name: &str) -> Option<(u32, Val, Option<Val>)> {
        for (i, b) in self.ctx.iter().enumerate().rev() {
            if b.name == name {
                return Some((
                    (self.ctx.len() - 1 - i) as u32,
                    b.ty.clone(),
                    b.value.clone(),
                ));
            }
        }
        None
    }

    fn conv(&mut self, a: &Val, b: &Val) -> bool {
        let mut c = ConvCtx {
            next: self.ctx.len(),
            metas: Some(&mut self.metas),
        };
        conv(self.g, &mut c, a, b)
    }

    /// Create a fresh metavariable.
    fn new_meta(&mut self, ty: Option<Val>) -> (RTerm, Val) {
        let id = self.metas.len();
        self.metas.push(MetaEntry::new(ty));
        (t_meta(id), Rc::new(Value::Meta(id)))
    }

    /// Instantiate every solved metavariable in `t`.  Unsolved metavariables
    /// are an error: the term is about to be stored in the environment.
    fn zonk(&self, depth: usize, t: &RTerm) -> Result<RTerm> {
        match &**t {
            Term::Sort(l) => Ok(t_sort(*l)),
            Term::Var(i) => Ok(t_var(*i)),
            Term::Pi(a, b, imp) => {
                let a = self.zonk(depth, a)?;
                let b = self.zonk(depth + 1, b)?;
                Ok(if *imp { t_pi_impl(a, b) } else { t_pi(a, b) })
            }
            Term::Lam(b) => Ok(t_lam(self.zonk(depth + 1, b)?)),
            Term::App(f, x) => Ok(t_app(self.zonk(depth, f)?, self.zonk(depth, x)?)),
            Term::Let(v, b) => Ok(t_let(self.zonk(depth, v)?, self.zonk(depth + 1, b)?)),
            Term::Const(c) => Ok(t_const(*c)),
            Term::Lit(n) => Ok(t_lit(*n)),
            Term::Meta(i) => {
                let entry = &self.metas[*i];
                match &entry.solution {
                    Some(v) => {
                        // The solution lives in the elaboration context;
                        // re-index it for the binders we are under.
                        let ctx_len = self.ctx.len() as u32;
                        let quoted = quote(self.g, self.ctx.len(), v);
                        Ok(lift(&quoted, depth as u32 - ctx_len, 0))
                    }
                    None => Err(Error::msg(format!(
                        "cannot infer implicit argument ?m{}",
                        i
                    ))),
                }
            }
        }
    }

    fn const_type(&self, id: usize) -> Val {
        self.g.const_type(id)
    }

    /// Instantiate a constant, automatically applying any section variables
    /// that are currently in scope.  This is what makes lemmas declared inside
    /// a `section ... end` usable without repeating the section parameters.
    fn instantiate_constant(&mut self, id: usize) -> Result<(RTerm, Val)> {
        let auto = self.g.consts[id].auto_vars.clone();
        let mut term = t_const(id);
        let mut ty = self.const_type(id);
        for var in auto {
            let Some((idx, local_ty, _)) = self.lookup(&var) else {
                break;
            };
            let (dom, clo) = match &*ty {
                Value::Pi(d, c, _) => (d.clone(), c.clone()),
                _ => break,
            };
            if !self.conv(&local_ty, &dom) {
                break;
            }
            let arg = t_var(idx);
            let av = self.eval(&arg);
            ty = apply_closure(self.g, &clo, av);
            term = t_app(term, arg);
        }
        Ok((term, ty))
    }

    /// Push surface binders into the local context. Used by `#check` and
    /// `#eval` inside a section.
    pub fn push_binders(&mut self, binders: &[Binder]) -> Result<()> {
        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("variable requires a type annotation"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            sort_level(&tty).ok_or_else(|| Error::msg("variable type annotation is not a type"))?;
            let dv = self.eval(&tt);
            self.push(b.name.clone(), dv, None);
        }
        Ok(())
    }

    pub fn infer(&mut self, e: &Expr) -> Result<(RTerm, Val)> {
        match e {
            Expr::Var(name) => {
                if let Some((idx, ty, _)) = self.lookup(name) {
                    return Ok((t_var(idx), ty));
                }
                if let Some(&id) = self.g.names.get(name) {
                    return self.instantiate_constant(id);
                }
                if let Some(res) = self.resolve_projection(name)? {
                    return Ok(res);
                }
                Err(Error::msg(format!("unknown identifier `{}`", name)))
            }
            Expr::Sort(s) => {
                let l = match s {
                    Sort::Prop => 0,
                    Sort::Type(n) => n + 1,
                };
                Ok((t_sort(l), Rc::new(Value::Sort(l + 1))))
            }
            Expr::Lit(n) => Ok((t_lit(*n), eval(self.g, &Env::new(), &t_const(self.g.nat)))),
            Expr::Eq(a, b) => self.infer_eq(a, b),
            Expr::BinOp(op, a, b) => {
                let f = Expr::Var(op.const_name().to_string());
                let e = Expr::App(Box::new(Expr::App(Box::new(f), a.clone())), b.clone());
                self.infer(&e)
            }
            Expr::App(f, x) => {
                let (tf, tyf) = self.infer(f)?;
                let (tf, tyf) = self.insert_implicits(tf, tyf)?;
                match &*tyf {
                    Value::Pi(dom, clo, _) => {
                        let ax = self.check(x, dom)?;
                        let av = self.eval(&ax);
                        let res = apply_closure(self.g, clo, av);
                        Ok((t_app(tf, ax), res))
                    }
                    _ => Err(Error::msg(format!(
                        "expected a function type, got {}",
                        pp_value(self.g, &tyf)
                    ))),
                }
            }
            Expr::Lam(binders, body) => self.infer_lam(binders, body),
            Expr::Pi(binders, body) => self.infer_pi(binders, body),
            Expr::Arrow(a, b) => {
                let binder = Binder {
                    name: None,
                    ty: Some((**a).clone()),
                    implicit: false,
                };
                self.infer_pi(&[binder], b)
            }
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => self.infer_let(name, ty, value, body),
            Expr::By(ts) => {
                if let [Tactic::Exact(e)] = &ts[..] {
                    self.infer(e)
                } else {
                    Err(Error::msg("cannot infer the type of a tactic proof"))
                }
            }
            Expr::Match { .. } => Err(Error::msg(
                "cannot infer the type of a `match`; annotate it",
            )),
            Expr::Hole => Ok(self.new_meta(None)),
        }
    }

    /// Resolve dot notation `x.field` for structure projections.
    fn resolve_projection(&mut self, name: &str) -> Result<Option<(RTerm, Val)>> {
        let Some(pos) = name.rfind('.') else {
            return Ok(None);
        };
        let (head, field) = (&name[..pos], &name[pos + 1..]);
        let Some((idx, hty, _)) = self.lookup(head) else {
            return Ok(None);
        };
        let (cid, args) = match &*hty {
            Value::Induct(id, params) => (*id, params.clone()),
            Value::Neutral(n) => match flatten_const(n) {
                Some((c, a)) => (c, a),
                None => return Ok(None),
            },
            _ => return Ok(None),
        };
        let proj_name = format!("{}.{}", self.g.consts[cid].name, field);
        let Some(&pid) = self.g.names.get(&proj_name) else {
            return Ok(None);
        };
        let (pterm, pty) = self.instantiate_constant(pid)?;

        // The explicit parameters of the projection are the trailing arguments
        // of the record type; find how many there are by looking for the
        // record argument itself.
        let mut found = None;
        for k in 0..=args.len() {
            let mut cur = pty.clone();
            let mut ok = true;
            for i in 0..k {
                let Value::Pi(_, clo, _) = &*cur else {
                    ok = false;
                    break;
                };
                let v = args[args.len() - k + i].clone();
                cur = apply_closure(self.g, clo, v);
            }
            if !ok {
                continue;
            }
            if let Value::Pi(dom, _, _) = &*cur {
                if self.conv(dom, &hty) {
                    found = Some(k);
                    break;
                }
            }
        }
        let Some(explicit) = found else {
            return Ok(None);
        };

        let mut term = pterm;
        let mut ty = pty;
        for i in 0..explicit {
            let v = &args[args.len() - explicit + i];
            let t = quote(self.g, self.ctx.len(), v);
            term = t_app(term, t.clone());
            ty = self.apply_pi(&ty, &t)?;
        }
        let head_term = t_var(idx);
        term = t_app(term, head_term.clone());
        ty = self.apply_pi(&ty, &head_term)?;
        Ok(Some((term, ty)))
    }

    /// Fill the leading implicit binders of a function type with fresh
    /// metavariables.
    fn insert_implicits(&mut self, mut term: RTerm, mut ty: Val) -> Result<(RTerm, Val)> {
        while let Value::Pi(dom, clo, true) = &*ty {
            let (mt, mv) = self.new_meta(Some(dom.clone()));
            term = t_app(term, mt);
            ty = apply_closure(self.g, clo, mv);
        }
        Ok((term, ty))
    }

    /// Structural induction on a variable, compiled to the type's recursor.
    ///
    /// The motive abstracts the scrutinee out of the goal; each case proves
    /// the motive applied to the corresponding constructor, with the
    /// constructor's arguments (and, for a recursive constructor, the
    /// induction hypothesis) in scope.
    fn tac_induction(
        &mut self,
        scrutinee: &Expr,
        cases: &[IndCase],
        expected: &Val,
    ) -> Result<RTerm> {
        // The scrutinee must be a variable in the context.
        let Expr::Var(name) = scrutinee else {
            return Err(Error::msg("`induction` target must be a variable"));
        };
        let Some((idx, ty, _)) = self.lookup(name) else {
            return Err(Error::msg(format!("unknown identifier `{}`", name)));
        };
        let (ind_id, params) = match &*ty {
            Value::Induct(id, ps) => (*id, ps.clone()),
            _ => {
                return Err(Error::msg(format!(
                    "`induction` needs an inductive type, but `{}` has type {}",
                    name,
                    pp_value(self.g, &ty)
                )))
            }
        };
        let type_name = self.g.consts[ind_id].name.clone();
        let level = self.universe.unwrap_or(0);
        let rec_name = match level {
            0 => format!("{}.rec", type_name),
            1 => format!("{}.recType", type_name),
            _ => {
                return Err(Error::msg(format!(
                    "`induction` cannot eliminate into universe level {}",
                    level
                )))
            }
        };
        let Some(&rec_id) = self.g.names.get(&rec_name) else {
            return Err(Error::msg(format!("`{}` has no recursor", rec_name)));
        };
        let ctor_info: Vec<(String, usize, Option<usize>)> = match &self.g.consts[ind_id].kind {
            ConstKind::Inductive(data) => data
                .ctors
                .iter()
                .map(|c| (c.name.clone(), c.arity, c.rec_index))
                .collect(),
            _ => return Err(Error::msg("malformed inductive type")),
        };

        // The motive abstracts the scrutinee out of the goal.  The abstracted
        // variable sits at level `ctx.len()`, one past the context, so the
        // body is quoted one level deeper and needs no further lifting.
        let scrutinee_val = self.eval(&t_var(idx));
        let mut found = false;
        // The abstraction variable is fresh, one past the context (the same
        // convention as `rewrite_once`), so it becomes the motive's lambda
        // binder.
        let motive_body = quote_abstract(
            self.g,
            self.ctx.len() + 1,
            expected,
            &scrutinee_val,
            self.ctx.len(),
            &mut found,
        );
        let motive_term = t_lam(motive_body);
        let motive_val = self.eval(&motive_term);

        let start = self.ctx.len();
        let mut branches = Vec::new();
        for (ci, (ctor_name, arity, rec_index)) in ctor_info.iter().enumerate() {
            let Some(case) = cases.iter().find(|c| {
                c.ctor == *ctor_name
                    || format!("{}.{}", type_name, c.ctor) == format!("{}.{}", type_name, ctor_name)
                        && c.ctor.rsplit('.').next() == Some(ctor_name.as_str())
            }) else {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "`induction` needs a case for constructor `{}`",
                    ctor_name
                )));
            };
            let expected_binders = arity + usize::from(rec_index.is_some());
            if case.binders.len() != expected_binders {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "constructor `{}` expects {} names, but the case binds {}",
                    ctor_name,
                    expected_binders,
                    case.binders.len()
                )));
            }

            // The constructor's argument types, in the current context.
            let ctor_full = format!("{}.{}", type_name, ctor_name);
            let ctor_id = *self
                .g
                .names
                .get(&ctor_full)
                .ok_or_else(|| Error::msg("malformed constructor"))?;
            let doms = self.ctor_arg_types(ctor_id, &params)?;

            let inner = self.ctx.len();
            let mut arg_vals: Vec<Val> = Vec::new();
            // The constructor's arguments, in order.
            for (i, bname) in case.binders.iter().take(*arity).enumerate() {
                let dom = doms[i].clone();
                let v = Rc::new(Value::Neutral(Neutral::Var(self.ctx.len())));
                arg_vals.push(v.clone());
                self.push(Some(bname.clone()), dom, Some(v));
            }
            // Then the induction hypothesis: the motive at the recursive
            // argument.
            if let Some(rec_pos) = rec_index {
                let ih_name = &case.binders[*arity];
                let ih_ty = apply(self.g, motive_val.clone(), arg_vals[*rec_pos].clone());
                self.push(Some(ih_name.clone()), ih_ty, None);
            }
            // The case's goal: the motive at the constructor application.
            let mut ctor_args: Vec<Val> = params.clone();
            ctor_args.extend(arg_vals.iter().cloned());
            let ctor_val = Rc::new(Value::Ctor(ctor_id, ci, ctor_args));
            let case_goal = apply(self.g, motive_val.clone(), ctor_val);
            let branch_term = self.check_tactics(&case.tactics, &case_goal);
            self.pop_to(inner);
            let branch_term = match branch_term {
                Ok(t) => t,
                Err(e) => {
                    self.pop_to(start);
                    return Err(e.prepend(&format!("in case `{}`:", ctor_name)));
                }
            };
            // The recursor's branch is a function of the constructor's
            // arguments and the induction hypothesis; the proof was elaborated
            // in exactly that context, so wrapping it in the lambdas needs no
            // re-indexing.
            let k = arity + usize::from(rec_index.is_some());
            let mut wrapped = branch_term;
            for _ in 0..k {
                wrapped = t_lam(wrapped);
            }
            branches.push(wrapped);
        }
        self.pop_to(start);

        // `rec params motive br1 .. brk scrutinee`.
        let mut term = t_const(rec_id);
        for p in &params {
            term = t_app(term, quote(self.g, self.ctx.len(), p));
        }
        term = t_app(term, motive_term);
        for b in branches {
            term = t_app(term, b);
        }
        term = t_app(term, t_var(idx));
        Ok(term)
    }

    fn apply_pi(&mut self, ty: &Val, arg: &RTerm) -> Result<Val> {
        let Value::Pi(_, clo, _) = &**ty else {
            return Err(Error::msg("expected a function type"));
        };
        let av = self.eval(arg);
        Ok(apply_closure(self.g, clo, av))
    }

    /// Elaborate a pattern match by compiling it to the recursor of the
    /// scrutinee's inductive type.  The motive is the constant motive
    /// `fun _ => expected`, so every arm has to produce the expected type.
    fn check_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[MatchArm],
        expected: &Val,
    ) -> Result<RTerm> {
        let (scrutinee_term, ty) = self.infer(scrutinee)?;
        let (ind_id, params) = match &*ty {
            Value::Induct(id, ps) => (*id, ps.clone()),
            _ => {
                return Err(Error::msg(format!(
                    "`match` needs an inductive type, but the scrutinee has type {}",
                    pp_value(self.g, &ty)
                )))
            }
        };
        let level = self.universe.unwrap_or(1);
        let rec_name = match level {
            0 => format!("{}.rec", self.g.consts[ind_id].name),
            1 => format!("{}.recType", self.g.consts[ind_id].name),
            _ => {
                return Err(Error::msg(format!(
                    "`match` cannot eliminate into universe level {}",
                    level
                )))
            }
        };
        let Some(&rec_id) = self.g.names.get(&rec_name) else {
            return Err(Error::msg(format!("`{}` has no recursor", rec_name)));
        };

        // The constructors of the inductive type.
        let type_name = self.g.consts[ind_id].name.clone();
        let ctors: Vec<(String, usize, usize, Option<usize>)> = match &self.g.consts[ind_id].kind {
            ConstKind::Inductive(data) => data
                .ctors
                .iter()
                .enumerate()
                .map(|(i, c)| (format!("{}.{}", type_name, c.name), i, c.arity, c.rec_index))
                .collect(),
            _ => return Err(Error::msg("malformed inductive type")),
        };

        let start = self.ctx.len();
        let mut branches: Vec<Option<RTerm>> = vec![None; ctors.len()];
        for arm in arms {
            let Some((_, index, arity, rec_index)) = ctors.iter().find(|(n, _, _, _)| {
                *n == arm.ctor || n.rsplit('.').next() == Some(arm.ctor.as_str())
            }) else {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "`match` has no case for constructor `{}`",
                    arm.ctor
                )));
            };
            if arm.binders.len() != *arity {
                self.pop_to(start);
                return Err(Error::msg(format!(
                    "constructor `{}` expects {} arguments, but the pattern binds {}",
                    arm.ctor,
                    arity,
                    arm.binders.len()
                )));
            }
            // The types of the constructor arguments.
            let ctor_id = *self
                .g
                .names
                .get(&ctors[*index].0)
                .ok_or_else(|| Error::msg("malformed constructor"))?;
            let doms = self.ctor_arg_types(ctor_id, &params)?;
            // The branch takes the constructor arguments and, for a recursive
            // constructor, the induction hypothesis (which has the expected
            // type for a constant motive).
            let inner = self.ctx.len();
            for (i, name) in arm.binders.iter().enumerate() {
                self.push(Some(name.clone()), doms[i].clone(), None);
            }
            let has_ih = rec_index.is_some();
            if has_ih {
                self.push(Some("ih".to_string()), expected.clone(), None);
            }
            let body_term = self.check(&arm.body, expected);
            self.pop_to(inner);
            let body_term = match body_term {
                Ok(t) => t,
                Err(e) => {
                    self.pop_to(start);
                    return Err(e);
                }
            };
            let mut branch_term = body_term;
            for _ in 0..arm.binders.len() + usize::from(has_ih) {
                branch_term = t_lam(branch_term);
            }
            branches[*index] = Some(branch_term);
        }
        self.pop_to(start);
        if branches.iter().any(|b| b.is_none()) {
            return Err(Error::msg(
                "`match` needs a case for every constructor of the inductive type",
            ));
        }
        let branches: Vec<RTerm> = branches.into_iter().map(|b| b.unwrap()).collect();

        // The compiled match: `rec params (fun _ => expected) br1 .. brk x`.
        // The quoted expected type lives in the current context; wrapping it
        // in the motive's lambda puts its free variables one binder deeper,
        // so it has to be lifted.
        let quoted_expected = quote(self.g, self.ctx.len(), expected);
        let motive = t_lam(lift(&quoted_expected, 1, 0));
        let mut term = t_const(rec_id);
        for p in &params {
            term = t_app(term, quote(self.g, self.ctx.len(), p));
        }
        term = t_app(term, motive);
        for b in branches {
            term = t_app(term, b);
        }
        term = t_app(term, scrutinee_term);
        Ok(term)
    }

    /// The types of the arguments of a constructor.
    fn ctor_arg_types(&self, ctor_id: usize, params: &[Val]) -> Result<Vec<Val>> {
        let mut cur = self.g.const_type(ctor_id);
        for pv in params {
            let Value::Pi(_, clo, _) = &*cur else {
                return Err(Error::msg("malformed constructor type"));
            };
            cur = apply_closure(self.g, clo, pv.clone());
        }
        let mut doms = Vec::new();
        let mut level = self.ctx.len();
        while let Value::Pi(dom, clo, _) = &*cur {
            doms.push(dom.clone());
            let fresh = Rc::new(Value::Neutral(Neutral::Var(level)));
            level += 1;
            cur = apply_closure(self.g, clo, fresh);
        }
        Ok(doms)
    }

    fn infer_eq(&mut self, a: &Expr, b: &Expr) -> Result<(RTerm, Val)> {
        let (ta, tya) = self.infer(a)?;
        let (tb, tyb) = self.infer(b)?;
        if !self.conv(&tya, &tyb) {
            return Err(Error::msg(format!(
                "equality arguments have different types: {} vs {}",
                pp_value(self.g, &tya),
                pp_value(self.g, &tyb)
            )));
        }
        let alpha = quote(self.g, self.ctx.len(), &tya);
        let term = t_app(t_app(t_app(t_const(self.g.eq), alpha), ta), tb);
        Ok((term, Rc::new(Value::Sort(0))))
    }

    fn infer_pi(&mut self, binders: &[Binder], body: &Expr) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let mut doms: Vec<RTerm> = Vec::new();
        let mut levels: Vec<Level> = Vec::new();

        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("binder requires a type annotation"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            let l = sort_level(&tty)
                .ok_or_else(|| Error::msg("binder type annotation is not a type"))?;
            let dv = self.eval(&tt);
            doms.push(tt);
            levels.push(l);
            self.push(b.name.clone(), dv, None);
        }

        let (bt, bty) = self.infer(body)?;
        let lb = sort_level(&bty).ok_or_else(|| Error::msg("expected a type"))?;
        self.pop_to(start);

        let mut term = bt;
        let mut level = lb;
        for i in (0..binders.len()).rev() {
            term = t_pi(doms[i].clone(), term);
            level = if level == 0 { 0 } else { levels[i].max(level) };
        }
        Ok((term, Rc::new(Value::Sort(level))))
    }

    fn infer_lam(&mut self, binders: &[Binder], body: &Expr) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let mut doms: Vec<RTerm> = Vec::new();

        for b in binders {
            let tyexpr =
                b.ty.as_ref()
                    .ok_or_else(|| Error::msg("cannot infer the type of an unannotated lambda"))?;
            let (tt, tty) = self.infer(tyexpr)?;
            sort_level(&tty).ok_or_else(|| Error::msg("lambda binder annotation is not a type"))?;
            let dv = self.eval(&tt);
            doms.push(tt);
            self.push(b.name.clone(), dv, None);
        }

        let (bt, bty) = self.infer(body)?;
        let cod = quote(self.g, self.ctx.len(), &bty);
        self.pop_to(start);

        let mut term = bt;
        let mut tyterm = cod;
        for i in (0..binders.len()).rev() {
            term = t_lam(term);
            tyterm = t_pi(doms[i].clone(), tyterm);
        }
        let tyval = self.eval(&tyterm);
        Ok((term, tyval))
    }

    fn infer_let(
        &mut self,
        name: &Option<String>,
        ty: &Option<Box<Expr>>,
        value: &Expr,
        body: &Expr,
    ) -> Result<(RTerm, Val)> {
        let start = self.ctx.len();
        let (vterm, vty) = match ty {
            Some(t) => {
                let (tt, tty) = self.infer(t)?;
                sort_level(&tty).ok_or_else(|| Error::msg("let type annotation is not a type"))?;
                let tv = self.eval(&tt);
                let vt = self.check(value, &tv)?;
                (vt, tv)
            }
            None => {
                let (vt, vty) = self.infer(value)?;
                (vt, vty)
            }
        };
        let vval = self.eval(&vterm);
        self.push(name.clone(), vty, Some(vval));
        let (bterm, bty) = self.infer(body)?;
        self.pop_to(start);
        Ok((subst_at(&bterm, &vterm, 0), bty))
    }

    pub fn check(&mut self, e: &Expr, expected: &Val) -> Result<RTerm> {
        match e {
            Expr::Lam(binders, body) => self.check_lam(binders, body, expected),
            Expr::Let {
                name,
                ty,
                value,
                body,
            } => self.check_let(name, ty, value, body, expected),
            Expr::Var(name) if name == "rfl" => self.elab_rfl(expected),
            Expr::Hole => {
                let (t, _) = self.new_meta(Some(expected.clone()));
                Ok(t)
            }
            Expr::By(ts) => self.check_tactics(ts, expected),
            Expr::Match { scrutinee, arms } => self.check_match(scrutinee, arms, expected),
            _ => {
                let (t, ty) = self.infer(e)?;
                let (t, ty) = self.insert_implicits(t, ty)?;
                if self.conv(&ty, expected) {
                    Ok(t)
                } else {
                    Err(Error::msg(format!(
                        "type mismatch: expected {}, got {}",
                        pp_value(self.g, expected),
                        pp_value(self.g, &ty)
                    )))
                }
            }
        }
    }

    fn check_lam(&mut self, binders: &[Binder], body: &Expr, expected: &Val) -> Result<RTerm> {
        let start = self.ctx.len();
        let mut exp = expected.clone();
        let n = binders.len();

        for b in binders {
            let (dom, clo) = match &*exp {
                Value::Pi(d, c, _) => (d.clone(), c.clone()),
                _ => {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "lambda has more arguments than the expected type {}",
                        pp_value(self.g, &exp)
                    )));
                }
            };

            if let Some(tyexpr) = &b.ty {
                let (tt, tty) = self.infer(tyexpr)?;
                sort_level(&tty)
                    .ok_or_else(|| Error::msg("lambda binder annotation is not a type"))?;
                let dv = self.eval(&tt);
                if !self.conv(&dv, &dom) {
                    self.pop_to(start);
                    return Err(Error::msg(format!(
                        "lambda binder type mismatch: expected {}, got {}",
                        pp_value(self.g, &dom),
                        pp_value(self.g, &dv)
                    )));
                }
            }

            self.push(b.name.clone(), dom.clone(), None);
            let lvl = self.ctx.len() - 1;
            let fresh = Rc::new(Value::Neutral(Neutral::Var(lvl)));
            exp = apply_closure(self.g, &clo, fresh);
        }

        let bodyt = self.check(body, &exp)?;
        self.pop_to(start);
        let mut t = bodyt;
        for _ in 0..n {
            t = t_lam(t);
        }
        Ok(t)
    }

    fn check_let(
        &mut self,
        name: &Option<String>,
        ty: &Option<Box<Expr>>,
        value: &Expr,
        body: &Expr,
        expected: &Val,
    ) -> Result<RTerm> {
        let start = self.ctx.len();
        let (vterm, vty) = match ty {
            Some(t) => {
                let (tt, tty) = self.infer(t)?;
                sort_level(&tty).ok_or_else(|| Error::msg("let type annotation is not a type"))?;
                let tv = self.eval(&tt);
                let vt = self.check(value, &tv)?;
                (vt, tv)
            }
            None => {
                let (vt, vty) = self.infer(value)?;
                (vt, vty)
            }
        };
        let vval = self.eval(&vterm);
        self.push(name.clone(), vty, Some(vval));
        let bterm = self.check(body, expected)?;
        self.pop_to(start);
        Ok(subst_at(&bterm, &vterm, 0))
    }

    fn check_tactics(&mut self, ts: &[Tactic], expected: &Val) -> Result<RTerm> {
        let Some(t) = ts.first() else {
            return Err(Error::msg("empty tactic block"));
        };
        let rest = &ts[1..];
        match t {
            Tactic::Rfl => {
                if !rest.is_empty() {
                    return Err(Error::msg("`rfl` closes the goal; remove trailing tactics"));
                }
                self.elab_rfl(expected)
            }
            Tactic::Exact(e) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`exact` closes the goal; remove trailing tactics",
                    ));
                }
                self.check(e, expected)
            }
            Tactic::Assumption => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`assumption` closes the goal; remove trailing tactics",
                    ));
                }
                let candidates: Vec<(usize, Val)> = self
                    .ctx
                    .iter()
                    .enumerate()
                    .map(|(i, b)| (i, b.ty.clone()))
                    .collect();
                for (i, ty) in candidates.into_iter().rev() {
                    if self.conv(&ty, expected) {
                        let idx = (self.ctx.len() - 1 - i) as u32;
                        return Ok(t_var(idx));
                    }
                }
                Err(Error::msg(format!(
                    "assumption failed: no hypothesis of type {}",
                    pp_value(self.g, expected)
                )))
            }
            Tactic::Apply(e) => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`apply` closes the goal; remove trailing tactics",
                    ));
                }
                // Count the explicit binders of `e`'s type and fill each one
                // with a hole; implicit binders are skipped (they are filled
                // by insertion when the application is elaborated).  The
                // conclusion is then unified with the goal.
                let (_, ty) = self.infer(e)?;
                let mut n = 0usize;
                let mut depth = 0usize;
                let mut cur = ty;
                loop {
                    let next = match &*cur {
                        Value::Pi(_, clo, imp) => Some((clo.clone(), *imp)),
                        _ => None,
                    };
                    let Some((clo, imp)) = next else {
                        break;
                    };
                    let fresh = Rc::new(Value::Neutral(Neutral::Var(self.ctx.len() + depth)));
                    depth += 1;
                    cur = apply_closure(self.g, &clo, fresh);
                    if !imp {
                        n += 1;
                    }
                }
                let mut term = (**e).clone();
                for _ in 0..n {
                    term = Expr::App(Box::new(term), Box::new(Expr::Hole));
                }
                self.check(&term, expected)
            }
            Tactic::Have { name, ty, body } => {
                // Elaborate the annotation and the proof, add the binding to
                // the context, and continue with the remaining tactics.
                let (tt, tty) = self.infer(ty)?;
                sort_level(&tty)
                    .ok_or_else(|| Error::msg("`have` type annotation is not a type"))?;
                let ty_val = self.eval(&tt);
                let bt = self.check(body, &ty_val)?;
                let bv = self.eval(&bt);
                let start = self.ctx.len();
                self.push(Some(name.clone()), ty_val, Some(bv));
                let rest_term = self.check_tactics(rest, expected);
                self.pop_to(start);
                let rest_term = rest_term?;
                // The term keeps the proof as a let-binding; inline it so the
                // term stays an ordinary application tree.
                Ok(subst_at(&rest_term, &bt, 0))
            }
            Tactic::Induction { scrutinee, cases } => {
                if !rest.is_empty() {
                    return Err(Error::msg(
                        "`induction` closes the goal; remove trailing tactics",
                    ));
                }
                self.tac_induction(scrutinee, cases, expected)
            }
            Tactic::Symm => self.tac_symm(rest, expected),
            Tactic::Rw(rules) => self.tac_rw(rules, rest, expected),
        }
    }

    fn tac_symm(&mut self, rest: &[Tactic], expected: &Val) -> Result<RTerm> {
        let (alpha, a, b) = match &**expected {
            Value::Neutral(Neutral::Const(c, args)) if *c == self.g.eq && args.len() == 3 => {
                (args[0].clone(), args[1].clone(), args[2].clone())
            }
            _ => {
                return Err(Error::msg(format!(
                    "symm failed: goal is not an equality, but {}",
                    pp_value(self.g, expected)
                )))
            }
        };
        let new_expected = Rc::new(Value::Neutral(Neutral::Const(
            self.g.eq,
            vec![alpha.clone(), b.clone(), a.clone()],
        )));
        let p = self.check_tactics(rest, &new_expected)?;
        let d = self.ctx.len();
        let proof = t_app(
            t_app(
                t_app(
                    t_app(t_const(self.g.eq_symm), quote(self.g, d, &alpha)),
                    quote(self.g, d, &b),
                ),
                quote(self.g, d, &a),
            ),
            p,
        );
        Ok(proof)
    }

    fn tac_rw(&mut self, rules: &[RwRule], rest: &[Tactic], expected: &Val) -> Result<RTerm> {
        let Some(rule) = rules.first() else {
            if rest.is_empty() {
                return self.elab_rfl(expected);
            }
            return self.check_tactics(rest, expected);
        };
        let (new_expected, info) = self.rewrite_once(rule, expected)?;
        let p = self.tac_rw(&rules[1..], rest, &new_expected)?;
        let proof = t_app(
            t_app(
                t_app(
                    t_app(
                        t_app(t_app(t_const(self.g.eq_rec), info.alpha), info.motive),
                        info.source,
                    ),
                    info.target,
                ),
                p,
            ),
            info.eq,
        );
        Ok(proof)
    }

    fn rewrite_once(&mut self, rule: &RwRule, expected: &Val) -> Result<(Val, RewriteInfo)> {
        let (ht, hty) = self.infer(&rule.expr)?;
        let (alpha, lhs, rhs) = match &*hty {
            Value::Neutral(Neutral::Const(c, args)) if *c == self.g.eq && args.len() == 3 => {
                (args[0].clone(), args[1].clone(), args[2].clone())
            }
            _ => {
                return Err(Error::msg(format!(
                    "rw expects an equality, got {}",
                    pp_value(self.g, &hty)
                )))
            }
        };

        let d = self.ctx.len();
        let (target, replacement, eq) = if rule.reverse {
            // h : lhs = rhs, rewrite rhs to lhs
            (rhs.clone(), lhs.clone(), ht)
        } else {
            // h : lhs = rhs, rewrite lhs to rhs; transport uses Eq.symm h
            let sym = t_app(
                t_app(
                    t_app(
                        t_app(t_const(self.g.eq_symm), quote(self.g, d, &alpha)),
                        quote(self.g, d, &lhs),
                    ),
                    quote(self.g, d, &rhs),
                ),
                ht,
            );
            (lhs.clone(), rhs.clone(), sym)
        };

        let target_level = self.ctx.len();
        let mut found = false;
        let body = quote_abstract(
            self.g,
            self.ctx.len() + 1,
            expected,
            &target,
            target_level,
            &mut found,
        );
        if !found {
            return Err(Error::msg(format!(
                "rw failed: did not find `{}` in the goal",
                pp_value(self.g, &target)
            )));
        }
        let motive = t_lam(body);
        let mval = self.eval(&motive);
        let new_expected = apply(self.g, mval, replacement.clone());

        let info = RewriteInfo {
            alpha: quote(self.g, d, &alpha),
            motive,
            source: quote(self.g, d, &replacement),
            target: quote(self.g, d, &target),
            eq,
        };
        Ok((new_expected, info))
    }

    fn elab_rfl(&mut self, expected: &Val) -> Result<RTerm> {
        if let Value::Neutral(Neutral::Const(c, args)) = &**expected {
            if *c == self.g.eq && args.len() == 3 {
                let alpha = &args[0];
                let x = &args[1];
                let y = &args[2];
                let mut cc = ConvCtx {
                    next: self.ctx.len(),
                    metas: Some(&mut self.metas),
                };
                if conv(self.g, &mut cc, x, y) {
                    let depth = self.ctx.len();
                    let at = quote(self.g, depth, alpha);
                    let xt = quote(self.g, depth, x);
                    return Ok(t_app(t_app(t_const(self.g.eq_refl), at), xt));
                }
                return Err(Error::msg(format!(
                    "rfl failed: `{}` is not definitionally equal to `{}`",
                    pp_value(self.g, x),
                    pp_value(self.g, y)
                )));
            }
        }
        Err(Error::msg(format!(
            "rfl failed: goal is not an equality, but {}",
            pp_value(self.g, expected)
        )))
    }
}

// ---------------------------------------------------------------------------
// Command elaboration
// ---------------------------------------------------------------------------

fn wrap_pi(doms: Vec<(RTerm, bool)>, body: RTerm) -> RTerm {
    doms.into_iter().rev().fold(
        body,
        |acc, (d, imp)| {
            if imp {
                t_pi_impl(d, acc)
            } else {
                t_pi(d, acc)
            }
        },
    )
}

fn wrap_lam(n: usize, body: RTerm) -> RTerm {
    (0..n).fold(body, |acc, _| t_lam(acc))
}

fn elab_params(el: &mut Elab<'_>, binders: &[Binder]) -> Result<Vec<(RTerm, bool)>> {
    let mut doms = Vec::new();
    for b in binders {
        let tyexpr =
            b.ty.as_ref()
                .ok_or_else(|| Error::msg("binder requires a type annotation"))?;
        let (tt, tty) = el.infer(tyexpr)?;
        sort_level(&tty).ok_or_else(|| Error::msg("binder type annotation is not a type"))?;
        let dv = el.eval(&tt);
        doms.push((tt, b.implicit));
        el.push(b.name.clone(), dv, None);
    }
    Ok(doms)
}

pub fn elab_definition(
    g: &Global,
    binders: &[Binder],
    ty: Option<&Expr>,
    body: &Expr,
) -> Result<(RTerm, RTerm)> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let n = binders.len();

    let (result_term, body_term) = match ty {
        Some(t) => {
            let (tt, tty) = el.infer(t)?;
            sort_level(&tty).ok_or_else(|| Error::msg("type annotation is not a type"))?;
            let tv = el.eval(&tt);
            let bt = el.check(body, &tv)?;
            (tt, bt)
        }
        None => {
            let (bt, bty) = el.infer(body)?;
            let rt = quote(g, el.ctx.len(), &bty);
            (rt, bt)
        }
    };

    let tyterm = el.zonk(0, &wrap_pi(doms, result_term))?;
    let bodyterm = el.zonk(0, &wrap_lam(n, body_term))?;
    validate_term(g, &el.ctx, &tyterm, Some(&bodyterm))?;
    Ok((tyterm, bodyterm))
}

pub fn elab_theorem(
    g: &Global,
    binders: &[Binder],
    ty: &Expr,
    body: &Expr,
) -> Result<(RTerm, RTerm)> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let n = binders.len();

    let (tt, tty) = el.infer(ty)?;
    sort_level(&tty).ok_or_else(|| Error::msg("theorem statement is not a type"))?;
    el.universe = sort_level(&tty);
    let tv = el.eval(&tt);
    let bt = el.check(body, &tv)?;

    let tyterm = el.zonk(0, &wrap_pi(doms, tt))?;
    let bodyterm = el.zonk(0, &wrap_lam(n, bt))?;
    validate_term(g, &el.ctx, &tyterm, Some(&bodyterm))?;
    Ok((tyterm, bodyterm))
}

pub fn elab_axiom_type(g: &Global, binders: &[Binder], ty: &Expr) -> Result<RTerm> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let (tt, tty) = el.infer(ty)?;
    sort_level(&tty).ok_or_else(|| Error::msg("axiom type is not a type"))?;
    let tyterm = el.zonk(0, &wrap_pi(doms, tt))?;
    validate_term(g, &el.ctx, &tyterm, None)?;
    Ok(tyterm)
}

pub fn check_expr(g: &Global, e: &Expr) -> Result<(RTerm, Val)> {
    let mut el = Elab::new(g);
    el.infer(e)
}

/// Flatten a neutral application into its head constant and arguments.
fn flatten_const(n: &Neutral) -> Option<(usize, Vec<Val>)> {
    match n {
        Neutral::Const(c, args) => Some((*c, args.clone())),
        Neutral::App(f, x) => {
            let (c, mut args) = flatten_const(f)?;
            args.push(x.clone());
            Some((c, args))
        }
        Neutral::Var(_) => None,
    }
}

pub fn elab_structure(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    fields: &[(String, Expr)],
) -> Result<()> {
    use std::collections::HashSet;

    let mut generated = vec![
        name.to_string(),
        format!("{}.mk", name),
        format!("{}.eta", name),
    ];
    for (f, _) in fields {
        generated.push(format!("{}.{}", name, f));
        generated.push(format!("{}.{}_mk", name, f));
    }
    let mut seen = HashSet::new();
    for n in &generated {
        if !seen.insert(n.clone()) {
            return Err(Error::msg(format!("duplicate generated name `{}`", n)));
        }
        if g.names.contains_key(n) {
            return Err(Error::msg(format!("`{}` has already been declared", n)));
        }
    }

    let all_params: Vec<Binder> = section_vars
        .iter()
        .cloned()
        .chain(params.iter().cloned())
        .collect();
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("structure parameters must have names"))
        })
        .collect::<Result<_>>()?;
    let explicit_vars: Vec<Expr> = explicit_names.iter().map(|n| mk_var(n)).collect();
    let foo_params = mk_app(mk_var(name), explicit_vars.clone());

    // A structure is an inductive type with a single constructor whose
    // arguments are the fields.
    let ctor_specs: Vec<CtorSpec> = vec![(
        "mk".to_string(),
        fields
            .iter()
            .map(|(fname, fty)| (Some(fname.clone()), fty.clone()))
            .collect(),
    )];
    let decl = declare_inductive_core(g, section_vars, auto_vars, name, params, &ctor_specs)?;

    // The universe of the field types decides which recursor is used.
    let mut field_levels = Vec::new();
    {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?;
        for (fname, fty) in fields {
            let (tt, tty) = el.infer(fty).map_err(|e| {
                Error::msg(format!(
                    "structure field `{}` is not well-typed: {}",
                    fname, e.msg
                ))
            })?;
            field_levels.push(sort_level(&tty).unwrap_or(1));
            // Later fields may refer to earlier ones.
            let dv = el.eval(&tt);
            el.push(Some(fname.clone()), dv, None);
        }
    }

    // The projections are definitions: `Name.field` is the recursor applied to
    // the matching argument of the constructor.
    for (i, (fname, fty)) in fields.iter().enumerate() {
        let rec = if field_levels[i] == 0 {
            decl.rec_prop
        } else {
            decl.rec_type
        }
        .ok_or_else(|| Error::msg("missing recursor"))?;
        // The type of the field, with the earlier fields replaced by their
        // projections of the record.
        let field_ty_at = |rec_var: &str| -> Expr {
            let mut map: std::collections::HashMap<String, Expr> = std::collections::HashMap::new();
            for (fname, _) in fields.iter().take(i) {
                let mut args = explicit_vars.clone();
                args.push(mk_var(rec_var));
                map.insert(
                    fname.clone(),
                    mk_app(mk_var(&format!("{}.{}", name, fname)), args),
                );
            }
            subst_expr(fty, &map)
        };
        let proj_ty = mk_pi(
            vec![(Some("r".to_string()), foo_params.clone())],
            field_ty_at("r"),
        );
        let motive = mk_lam(
            vec![(Some("x".to_string()), foo_params.clone())],
            field_ty_at("x"),
        );
        let branch = mk_lam(
            fields
                .iter()
                .map(|(n, t)| (Some(n.clone()), t.clone()))
                .collect(),
            mk_var(&fields[i].0),
        );
        let mut rec_args = explicit_vars.clone();
        rec_args.push(motive);
        rec_args.push(branch);
        rec_args.push(mk_var("r"));
        let proj_def = mk_lam(
            vec![(Some("r".to_string()), foo_params.clone())],
            mk_app(mk_var(&g.consts[rec].name.clone()), rec_args),
        );
        let (tyterm, bodyterm) = elab_definition(g, &all_params, Some(&proj_ty), &proj_def)?;
        g.add_def(
            &format!("{}.{}", name, fname),
            tyterm,
            bodyterm,
            auto_vars.to_vec(),
        )?;
    }

    // The computation axiom of each field: the projection of the constructor
    // is the field itself.
    let field_binders: Vec<(Option<String>, Expr)> = fields
        .iter()
        .map(|(n, t)| (Some(n.clone()), t.clone()))
        .collect();
    for (i, (fname, _fty)) in fields.iter().enumerate() {
        // `Eq` requires its type argument to live in `Type`, so a Prop-valued
        // field gets no computation axiom (the projection already computes
        // definitionally).
        if field_levels[i] == 0 {
            continue;
        }
        let mut mk_args = explicit_vars.clone();
        for (n, _) in fields.iter() {
            mk_args.push(mk_var(n));
        }
        let mut proj_args = explicit_vars.clone();
        proj_args.push(mk_app(mk_var(&format!("{}.mk", name)), mk_args));
        let eq_lhs = mk_app(mk_var(&format!("{}.{}", name, fname)), proj_args);
        let ax_ty = mk_pi(
            field_binders.clone(),
            Expr::Eq(Box::new(eq_lhs), Box::new(mk_var(&fields[i].0))),
        );
        let tyterm = elab_axiom_type(g, &all_params, &ax_ty)?;
        g.add_axiom(
            &format!("{}.{}_mk", name, fname),
            tyterm,
            auto_vars.to_vec(),
        )?;
    }

    // Eta: a record is determined by its fields.
    {
        let mut mk_args = explicit_vars.clone();
        for (fname, _) in fields.iter() {
            let mut proj_args = explicit_vars.clone();
            proj_args.push(mk_var("r"));
            mk_args.push(mk_app(mk_var(&format!("{}.{}", name, fname)), proj_args));
        }
        let mk_term = mk_app(mk_var(&format!("{}.mk", name)), mk_args);
        let ax_ty = mk_pi(
            vec![(Some("r".to_string()), foo_params.clone())],
            Expr::Eq(Box::new(mk_term), Box::new(mk_var("r"))),
        );
        let tyterm = elab_axiom_type(g, &all_params, &ax_ty)?;
        g.add_axiom(&format!("{}.eta", name), tyterm, auto_vars.to_vec())?;
    }

    Ok(())
}

/// Elaborate an `inductive` declaration into an inductive type.
///
/// Generates the type former, the constructors and two recursors: `Name.rec`
/// (eliminating into `Prop`) and `Name.recType` (eliminating into `Type`).
/// The recursors reduce definitionally when applied to a constructor.
/// A constructor: its name and the telescope of its arguments.
type CtorSpec = (String, Vec<(Option<String>, Expr)>);

fn declare_inductive_core(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    ctor_specs: &[CtorSpec],
) -> Result<InductDecl> {
    use std::collections::HashSet;

    let mut decl = InductDecl {
        name_id: 0,
        ctor_ids: Vec::new(),
        rec_prop: None,
        rec_type: None,
    };
    let mut ctor_ids: Vec<usize> = Vec::new();
    let mut generated = vec![
        name.to_string(),
        format!("{}.rec", name),
        format!("{}.recType", name),
    ];
    for (c, _) in ctor_specs {
        generated.push(format!("{}.{}", name, c));
    }
    let mut seen = HashSet::new();
    for n in &generated {
        if !seen.insert(n.clone()) {
            return Err(Error::msg(format!("duplicate generated name `{}`", n)));
        }
        if g.names.contains_key(n) {
            return Err(Error::msg(format!("`{}` has already been declared", n)));
        }
    }

    let all_params: Vec<Binder> = section_vars
        .iter()
        .cloned()
        .chain(params.iter().cloned())
        .collect();
    let param_count = all_params.len();
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("inductive parameters must have names"))
        })
        .collect::<Result<_>>()?;

    // The type former: `(params) -> Type`.
    let param_doms = {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?
    };
    let name_ty = wrap_pi(
        param_doms
            .clone()
            .into_iter()
            .map(|(d, _)| (d, false))
            .collect(),
        t_sort(1),
    );
    let data = InductiveData {
        params: param_count,
        ctors: Vec::new(),
    };
    let name_id = g.add_const(
        name,
        name_ty,
        ConstKind::Inductive(data.clone()),
        auto_vars.to_vec(),
    )?;

    // `Name params`, written in surface syntax (section variables are applied
    // automatically, so only the explicit parameters appear here).
    let foo_params = mk_app(
        mk_var(name),
        explicit_names.iter().map(|n| mk_var(n)).collect(),
    );

    // Decompose the constructor types and elaborate them.
    struct Ctor {
        name: String,
        binders: Vec<(Option<String>, Expr)>,
        arity: usize,
        rec_index: Option<usize>,
        ty: RTerm,
    }
    let mut ctor_info = Vec::new();
    {
        let mut el = Elab::new(g);
        elab_params(&mut el, &all_params)?;
        for (cname, spec) in ctor_specs {
            let binders = spec;
            // Name the arguments, and find the recursive one.
            let mut named: Vec<(Option<String>, Expr)> = Vec::new();
            let mut rec_index = None;
            for (i, (bname, bty)) in binders.iter().enumerate() {
                let nm = bname.clone().unwrap_or_else(|| format!("a{}", i + 1));
                if is_recursive_arg(bty, name, &explicit_names) {
                    if rec_index.is_some() {
                        return Err(Error::msg(format!(
                            "constructor `{}` has more than one recursive argument",
                            cname
                        )));
                    }
                    rec_index = Some(i);
                }
                named.push((Some(nm), bty.clone()));
            }
            // Elaborate the type of the constructor.
            let surface = mk_pi(
                all_params
                    .iter()
                    .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                    .collect(),
                mk_pi(named.clone(), foo_params.clone()),
            );
            let (tt, tty) = el.infer(&surface)?;
            sort_level(&tty).ok_or_else(|| Error::msg("constructor type is not a type"))?;
            ctor_info.push(Ctor {
                name: cname.clone(),
                arity: named.len(),
                rec_index,
                binders: named,
                ty: tt,
            });
        }
    }

    let data = InductiveData {
        params: param_count,
        ctors: ctor_info
            .iter()
            .map(|c| CtorInfo {
                name: c.name.clone(),
                arity: c.arity,
                rec_index: c.rec_index,
            })
            .collect(),
    };

    // The type former now knows its constructors.
    g.consts[name_id].kind = ConstKind::Inductive(data.clone());

    // The constructors.
    for (i, c) in ctor_info.iter().enumerate() {
        let id = g.add_const(
            &format!("{}.{}", name, c.name),
            c.ty.clone(),
            ConstKind::Constructor(data.clone(), i),
            auto_vars.to_vec(),
        )?;
        ctor_ids.push(id);
    }
    decl.name_id = name_id;

    // The recursors: one eliminating into `Prop`, one into `Type`.
    for (suffix, level) in [("rec", 0u32), ("recType", 1u32)] {
        let motive_ty = mk_arrow(
            foo_params.clone(),
            Expr::Sort(if level == 0 {
                Sort::Prop
            } else {
                Sort::Type(0)
            }),
        );
        let mut branches = Vec::new();
        for c in ctor_info.iter() {
            let arg_names: Vec<String> =
                c.binders.iter().map(|(n, _)| n.clone().unwrap()).collect();
            // The constructor applied to the parameters and its arguments.
            let ctor_app = mk_app(
                mk_var(&format!("{}.{}", name, c.name)),
                explicit_names
                    .iter()
                    .map(|n| mk_var(n))
                    .chain(arg_names.iter().map(|n| mk_var(n)))
                    .collect(),
            );
            let bty = match c.rec_index {
                Some(i) => {
                    // The induction hypothesis is the motive applied to the
                    // recursive argument.
                    let ih_ty = mk_app(mk_var("motive"), vec![mk_var(&arg_names[i])]);
                    mk_pi(
                        c.binders.clone(),
                        mk_pi(
                            vec![(Some("ih".to_string()), ih_ty)],
                            mk_app(mk_var("motive"), vec![ctor_app]),
                        ),
                    )
                }
                None => mk_pi(c.binders.clone(), mk_app(mk_var("motive"), vec![ctor_app])),
            };
            branches.push((Some(format!("br{}", branches.len())), bty));
        }
        let rec_ty = mk_pi(
            all_params
                .iter()
                .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                .collect(),
            mk_pi(
                vec![(Some("motive".to_string()), motive_ty)],
                mk_pi(
                    branches,
                    mk_pi(
                        vec![(Some("x".to_string()), foo_params.clone())],
                        mk_app(mk_var("motive"), vec![mk_var("x")]),
                    ),
                ),
            ),
        );
        let (rt, rty) = {
            let mut el = Elab::new(g);
            elab_params(&mut el, &all_params)?;
            let (tt, tty) = el.infer(&rec_ty)?;
            sort_level(&tty).ok_or_else(|| Error::msg("recursor type is not a type"))?;
            (tt, tty)
        };
        let _ = rty;
        let rec_id = g.add_const(
            &format!("{}.{}", name, suffix),
            rt,
            ConstKind::Recursor(data.clone(), level),
            auto_vars.to_vec(),
        )?;
        match suffix {
            "rec" => decl.rec_prop = Some(rec_id),
            _ => decl.rec_type = Some(rec_id),
        }
    }
    decl.ctor_ids = ctor_ids;
    Ok(decl)
}

/// The constants generated for an inductive type.
pub struct InductDecl {
    pub name_id: usize,
    pub ctor_ids: Vec<usize>,
    pub rec_prop: Option<usize>,
    pub rec_type: Option<usize>,
}

/// Declare an inductive type from the source-level types of its constructors.
pub fn elab_inductive(
    g: &mut Global,
    section_vars: &[Binder],
    auto_vars: &[String],
    name: &str,
    params: &[Binder],
    ctors: &[(String, Expr)],
) -> Result<()> {
    let explicit_names: Vec<String> = params
        .iter()
        .map(|b| {
            b.name
                .clone()
                .ok_or_else(|| Error::msg("inductive parameters must have names"))
        })
        .collect::<Result<_>>()?;
    let mut specs = Vec::new();
    for (cname, cty) in ctors {
        let (binders, result) = decompose_surface(cty);
        // The result must be the inductive type itself.
        let (head, args) = flatten_app(&result);
        let head_ok = matches!(&head, Expr::Var(v) if v == name);
        let args_ok = args.len() == explicit_names.len()
            && args
                .iter()
                .zip(explicit_names.iter())
                .all(|(a, n)| matches!(a, Expr::Var(v) if v == n));
        if !(head_ok && args_ok) {
            return Err(Error::msg(format!(
                "constructor `{}` must return `{}`",
                cname, name
            )));
        }
        specs.push((cname.clone(), binders));
    }
    declare_inductive_core(g, section_vars, auto_vars, name, params, &specs)?;
    Ok(())
}

/// Flatten a surface application into its head and arguments.
fn mk_var(n: &str) -> Expr {
    Expr::Var(n.to_string())
}

fn mk_app(f: Expr, args: Vec<Expr>) -> Expr {
    args.into_iter()
        .fold(f, |acc, a| Expr::App(Box::new(acc), Box::new(a)))
}

fn mk_pi(binders: Vec<(Option<String>, Expr)>, body: Expr) -> Expr {
    Expr::Pi(
        binders
            .into_iter()
            .map(|(n, t)| Binder {
                name: n,
                ty: Some(t),
                implicit: false,
            })
            .collect(),
        Box::new(body),
    )
}

fn mk_arrow(a: Expr, b: Expr) -> Expr {
    Expr::Arrow(Box::new(a), Box::new(b))
}

fn mk_lam(binders: Vec<(Option<String>, Expr)>, body: Expr) -> Expr {
    Expr::Lam(
        binders
            .into_iter()
            .map(|(n, t)| Binder {
                name: n,
                ty: Some(t),
                implicit: false,
            })
            .collect(),
        Box::new(body),
    )
}

/// Replace the free variables named in `map` by the given expressions.
fn subst_expr(e: &Expr, map: &std::collections::HashMap<String, Expr>) -> Expr {
    match e {
        Expr::Var(n) => map.get(n).cloned().unwrap_or_else(|| e.clone()),
        Expr::App(f, x) => Expr::App(Box::new(subst_expr(f, map)), Box::new(subst_expr(x, map))),
        Expr::Lam(bs, body) => Expr::Lam(bs.clone(), Box::new(subst_expr(body, map))),
        Expr::Pi(bs, body) => Expr::Pi(bs.clone(), Box::new(subst_expr(body, map))),
        Expr::Arrow(a, b) => {
            Expr::Arrow(Box::new(subst_expr(a, map)), Box::new(subst_expr(b, map)))
        }
        Expr::Eq(a, b) => Expr::Eq(Box::new(subst_expr(a, map)), Box::new(subst_expr(b, map))),
        Expr::BinOp(op, a, b) => Expr::BinOp(
            *op,
            Box::new(subst_expr(a, map)),
            Box::new(subst_expr(b, map)),
        ),
        Expr::Let {
            name,
            ty,
            value,
            body,
        } => Expr::Let {
            name: name.clone(),
            ty: ty.clone().map(|t| Box::new(subst_expr(&t, map))),
            value: Box::new(subst_expr(value, map)),
            body: Box::new(subst_expr(body, map)),
        },
        Expr::By(ts) => Expr::By(ts.clone()),
        Expr::Match { scrutinee, arms } => Expr::Match {
            scrutinee: Box::new(subst_expr(scrutinee, map)),
            arms: arms.clone(),
        },
        Expr::Sort(s) => Expr::Sort(s.clone()),
        Expr::Lit(n) => Expr::Lit(*n),
        Expr::Hole => Expr::Hole,
    }
}

/// Split a surface type into its telescope and its result.
fn decompose_surface(t: &Expr) -> (Vec<(Option<String>, Expr)>, Expr) {
    match t {
        Expr::Arrow(a, b) => {
            let (mut binders, result) = decompose_surface(b);
            let mut out = vec![(None, (**a).clone())];
            out.append(&mut binders);
            (out, result)
        }
        Expr::Pi(binders, body) => {
            let (mut rest, result) = decompose_surface(body);
            let mut out: Vec<(Option<String>, Expr)> = binders
                .iter()
                .map(|b| (b.name.clone(), b.ty.clone().unwrap_or(Expr::Hole)))
                .collect();
            out.append(&mut rest);
            (out, result)
        }
        other => (Vec::new(), other.clone()),
    }
}

fn flatten_app(e: &Expr) -> (Expr, Vec<Expr>) {
    match e {
        Expr::App(f, x) => {
            let (head, mut args) = flatten_app(f);
            args.push((**x).clone());
            (head, args)
        }
        other => (other.clone(), Vec::new()),
    }
}

/// Is the given argument type syntactically `Name params`?
fn is_recursive_arg(ty: &Expr, name: &str, explicit: &[String]) -> bool {
    let (head, args) = flatten_app(ty);
    matches!(&head, Expr::Var(v) if v == name)
        && args.len() == explicit.len()
        && args
            .iter()
            .zip(explicit.iter())
            .all(|(a, n)| matches!(a, Expr::Var(v) if v == n))
}

// ---------------------------------------------------------------------------
// Kernel-term type checking
// ---------------------------------------------------------------------------

/// Pretty-print a kernel term by evaluating it in the given context.
fn pp_term(g: &Global, ctx: &[Binding], t: &RTerm) -> String {
    pp_value(g, &eval(g, &elab_env(ctx), t))
}

/// Check the zonked type (and body, if any) of a declaration before it is
/// stored in the environment.
fn validate_term(
    g: &Global,
    ctx: &[Binding],
    tyterm: &RTerm,
    bodyterm: Option<&RTerm>,
) -> Result<()> {
    let mut check_ctx = ctx.to_vec();
    check_core_term(g, &mut check_ctx, tyterm, None)
        .map_err(|e| e.prepend(&format!("in type {}:", pp_term(g, ctx, tyterm))))?;
    if let Some(bodyterm) = bodyterm {
        let ty_val = eval(g, &elab_env(ctx), tyterm);
        let mut check_ctx = ctx.to_vec();
        check_core_term(g, &mut check_ctx, bodyterm, Some(&ty_val))
            .map_err(|e| e.prepend(&format!("in body {}:", pp_term(g, ctx, bodyterm))))?;
    }
    Ok(())
}

/// Substitute `x` for the innermost variable (de Bruijn index `depth`) of `t`.
fn subst_at(t: &RTerm, x: &RTerm, depth: u32) -> RTerm {
    match &**t {
        Term::Sort(l) => t_sort(*l),
        Term::Var(i) => {
            if *i == depth {
                lift(x, depth, 0)
            } else if *i > depth {
                t_var(i - 1)
            } else {
                t_var(*i)
            }
        }
        Term::Pi(a, b, imp) => Rc::new(Term::Pi(
            subst_at(a, x, depth),
            subst_at(b, x, depth + 1),
            *imp,
        )),
        Term::Lam(b) => t_lam(subst_at(b, x, depth + 1)),
        Term::App(f, y) => t_app(subst_at(f, x, depth), subst_at(y, x, depth)),
        Term::Let(v, b) => t_let(subst_at(v, x, depth), subst_at(b, x, depth + 1)),
        Term::Const(c) => t_const(*c),
        Term::Lit(n) => t_lit(*n),
        Term::Meta(i) => t_meta(*i),
    }
}

/// Type-check a kernel term (with an optional expected type) and return its
/// type.
///
/// This runs on *zonked* terms, right before they are stored in the
/// environment, so a term produced by elaboration (including one whose
/// metavariables were solved by unification) cannot enter the environment
/// unless it really type-checks.
fn check_core_term(
    g: &Global,
    ctx: &mut Vec<Binding>,
    t: &RTerm,
    expected: Option<&Val>,
) -> Result<Val> {
    let ty = match &**t {
        Term::Sort(l) => Rc::new(Value::Sort(l + 1)),
        Term::Lit(_) => eval(g, &Env::new(), &t_const(g.nat)),
        Term::Const(c) => g.const_type(*c),
        Term::Meta(_) => {
            return Err(Error::msg("ill-typed term: unsolved metavariable"));
        }
        Term::Var(i) => {
            let n = ctx.len();
            let i = *i as usize;
            if i >= n {
                return Err(Error::msg(format!(
                    "ill-typed term: de Bruijn index {} out of range",
                    i
                )));
            }
            ctx[n - 1 - i].ty.clone()
        }
        Term::Pi(a, b, _) => {
            let ta = check_core_term(g, ctx, a, None)?;
            let la = sort_level(&ta)
                .ok_or_else(|| Error::msg("ill-typed term: Pi domain is not a type"))?;
            let av = eval(g, &elab_env(ctx), a);
            ctx.push(Binding {
                name: "#".to_string(),
                ty: av,
                value: None,
            });
            let tb = check_core_term(g, ctx, b, None);
            ctx.pop();
            let tb = tb?;
            let lb = sort_level(&tb)
                .ok_or_else(|| Error::msg("ill-typed term: Pi codomain is not a type"))?;
            // Impredicative Prop, matching infer_pi.
            Rc::new(Value::Sort(if lb == 0 { 0 } else { la.max(lb) }))
        }
        Term::Lam(b) => {
            let Some(exp) = expected else {
                return Err(Error::msg(
                    "ill-typed term: lambda without an expected type",
                ));
            };
            let Value::Pi(dom, clo, _) = &**exp else {
                return Err(Error::msg(
                    "ill-typed term: lambda against a non-function type",
                ));
            };
            ctx.push(Binding {
                name: "#".to_string(),
                ty: dom.clone(),
                value: None,
            });
            let fresh = Rc::new(Value::Neutral(Neutral::Var(ctx.len() - 1)));
            let body_ty = apply_closure(g, clo, fresh);
            let r = check_core_term(g, ctx, b, Some(&body_ty));
            ctx.pop();
            r?;
            exp.clone()
        }
        Term::App(f, x) => {
            // A beta-redex is checked after substitution.
            if let Term::Lam(body) = &**f {
                let redex = subst_at(body, x, 0);
                return check_core_term(g, ctx, &redex, expected);
            }
            let tf = check_core_term(g, ctx, f, None)?;
            let Value::Pi(dom, clo, _) = &*tf else {
                return Err(Error::msg("ill-typed term: applying a non-function"));
            };
            check_core_term(g, ctx, x, Some(dom))?;
            let xv = eval(g, &elab_env(ctx), x);
            apply_closure(g, clo, xv)
        }
        Term::Let(v, b) => {
            let tv = check_core_term(g, ctx, v, None)?;
            let vv = eval(g, &elab_env(ctx), v);
            ctx.push(Binding {
                name: "#".to_string(),
                ty: tv,
                value: Some(vv),
            });
            let r = check_core_term(g, ctx, b, expected);
            ctx.pop();
            r?
        }
    };
    if let Some(exp) = expected {
        let mut c = ConvCtx::without_metas(ctx.len());
        if !conv(g, &mut c, &ty, exp) {
            return Err(Error::msg(format!(
                "ill-typed term: expected {}, got {}",
                pp_value(g, exp),
                pp_value(g, &ty)
            )));
        }
    }
    Ok(ty)
}

/// The evaluation environment for a context of bindings: binder `i` is the
/// neutral variable at level `i`, unless it has a known value.
fn elab_env(ctx: &[Binding]) -> Env {
    let mut env = Env::new();
    for (i, b) in ctx.iter().enumerate() {
        let v = match &b.value {
            Some(v) => v.clone(),
            None => Rc::new(Value::Neutral(Neutral::Var(i))),
        };
        env = env.extend(v);
    }
    env
}
