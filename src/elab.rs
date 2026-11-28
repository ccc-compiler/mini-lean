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
}

impl<'g> Elab<'g> {
    pub fn new(g: &'g Global) -> Elab<'g> {
        Elab { g, ctx: Vec::new() }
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

    fn conv(&self, a: &Val, b: &Val) -> bool {
        let mut c = ConvCtx {
            next: self.ctx.len(),
        };
        conv(self.g, &mut c, a, b)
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
                Value::Pi(d, c) => (d.clone(), c.clone()),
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
                match &*tyf {
                    Value::Pi(dom, clo) => {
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
            Expr::Hole => Err(Error::msg("cannot infer the type of `_`")),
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
        let Some((cid, args)) = flatten_const(&match &*hty {
            Value::Neutral(n) => n.clone(),
            _ => return Ok(None),
        }) else {
            return Ok(None);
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
                let Value::Pi(_, clo) = &*cur else {
                    ok = false;
                    break;
                };
                let v = args[args.len() - k + i].clone();
                cur = apply_closure(self.g, clo, v);
            }
            if !ok {
                continue;
            }
            if let Value::Pi(dom, _) = &*cur {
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

    fn apply_pi(&mut self, ty: &Val, arg: &RTerm) -> Result<Val> {
        let Value::Pi(_, clo) = &**ty else {
            return Err(Error::msg("expected a function type"));
        };
        let av = self.eval(arg);
        Ok(apply_closure(self.g, clo, av))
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
        Ok((t_let(vterm, bterm), bty))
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
            Expr::By(ts) => self.check_tactics(ts, expected),
            _ => {
                let (t, ty) = self.infer(e)?;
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
                Value::Pi(d, c) => (d.clone(), c.clone()),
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
        Ok(t_let(vterm, bterm))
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
                for (i, b) in self.ctx.iter().enumerate().rev() {
                    if self.conv(&b.ty, expected) {
                        let idx = (self.ctx.len() - 1 - i) as u32;
                        return Ok(t_var(idx));
                    }
                }
                Err(Error::msg(format!(
                    "assumption failed: no hypothesis of type {}",
                    pp_value(self.g, expected)
                )))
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

    fn elab_rfl(&self, expected: &Val) -> Result<RTerm> {
        if let Value::Neutral(Neutral::Const(c, args)) = &**expected {
            if *c == self.g.eq && args.len() == 3 {
                let alpha = &args[0];
                let x = &args[1];
                let y = &args[2];
                let mut cc = ConvCtx {
                    next: self.ctx.len(),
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

fn wrap_pi(doms: Vec<RTerm>, body: RTerm) -> RTerm {
    doms.into_iter().rev().fold(body, |acc, d| t_pi(d, acc))
}

fn wrap_lam(n: usize, body: RTerm) -> RTerm {
    (0..n).fold(body, |acc, _| t_lam(acc))
}

fn elab_params(el: &mut Elab<'_>, binders: &[Binder]) -> Result<Vec<RTerm>> {
    let mut doms = Vec::new();
    for b in binders {
        let tyexpr =
            b.ty.as_ref()
                .ok_or_else(|| Error::msg("binder requires a type annotation"))?;
        let (tt, tty) = el.infer(tyexpr)?;
        sort_level(&tty).ok_or_else(|| Error::msg("binder type annotation is not a type"))?;
        let dv = el.eval(&tt);
        doms.push(tt);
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

    let tyterm = wrap_pi(doms, result_term);
    let bodyterm = wrap_lam(n, body_term);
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
    let tv = el.eval(&tt);
    let bt = el.check(body, &tv)?;

    let tyterm = wrap_pi(doms, tt);
    let bodyterm = wrap_lam(n, bt);
    Ok((tyterm, bodyterm))
}

pub fn elab_axiom_type(g: &Global, binders: &[Binder], ty: &Expr) -> Result<RTerm> {
    let mut el = Elab::new(g);
    let doms = elab_params(&mut el, binders)?;
    let (tt, tty) = el.infer(ty)?;
    sort_level(&tty).ok_or_else(|| Error::msg("axiom type is not a type"))?;
    Ok(wrap_pi(doms, tt))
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

fn apply_terms(f: RTerm, args: &[RTerm]) -> RTerm {
    args.iter().fold(f, |acc, a| t_app(acc, a.clone()))
}

fn params_in_ctx(param_count: usize, under: usize) -> Vec<RTerm> {
    (0..param_count)
        .map(|i| t_var((under + (param_count - 1 - i)) as u32))
        .collect()
}

/// Elaborate a `structure` declaration into an axiomatic record type.
///
/// The generated API is:
///   - `Name : (params) -> Type`
///   - `Name.mk : (params) -> fields -> Name params`
///   - `Name.field : (params) -> Name params -> field_type`
///   - `Name.field_mk` and `Name.eta` computation/eta axioms
///
/// This is a lightweight stand-in for inductive records: the type former and
/// projections are axioms, while the constructor/projection equations are
/// generated consistently. Fields may depend on earlier fields.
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
    let param_count = all_params.len();

    // Field types may mention the parameters and the section variables, but not
    // the earlier fields: projections are opaque, so a dependent field could
    // not be given a well-typed computation axiom.
    let (param_doms, field_doms) = {
        let mut el = Elab::new(g);
        let param_doms = elab_params(&mut el, &all_params)?;
        let mut field_doms = Vec::new();
        for (fname, fty) in fields {
            let (tt, tty) = el.infer(fty).map_err(|e| {
                Error::msg(format!(
                    "structure field `{}` is not well-typed (fields may not depend on \
                     earlier fields): {}",
                    fname, e.msg
                ))
            })?;
            sort_level(&tty).ok_or_else(|| {
                Error::msg(format!("type of structure field `{}` is not a type", fname))
            })?;
            field_doms.push(tt);
        }
        (param_doms, field_doms)
    };

    let field_count = fields.len();
    let name_ty = wrap_pi(param_doms.clone(), t_sort(1));
    let name_id = g.add_axiom(name, name_ty, auto_vars.to_vec())?;

    // The domain of the i-th field lives under the i previous field binders.
    let shifted_field_doms: Vec<RTerm> = field_doms
        .iter()
        .enumerate()
        .map(|(i, d)| shift(d, i as u32))
        .collect();

    let ctor_body = apply_terms(t_const(name_id), &params_in_ctx(param_count, field_count));
    let ctor_ty = wrap_pi(
        param_doms.clone(),
        wrap_pi(shifted_field_doms.clone(), ctor_body),
    );
    let mk_id = g.add_axiom(&format!("{}.mk", name), ctor_ty, auto_vars.to_vec())?;

    // The value of a field type, evaluated in a context holding the
    // parameters (and, for projections, the record).
    let params_env = || -> Env {
        let mut env = Env::new();
        for p in 0..param_count {
            env = env.extend(Rc::new(Value::Neutral(Neutral::Var(p))));
        }
        env
    };

    let mut proj_ids = Vec::new();
    for i in 0..field_count {
        // The field type does not depend on the record, so it is evaluated in
        // the parameter context and then quoted one level deeper (the extra
        // level is the record itself).
        let v = eval(g, &params_env(), &field_doms[i]);
        let result_ty = quote(g, param_count + 1, &v);
        let name_params = apply_terms(t_const(name_id), &params_in_ctx(param_count, 0));
        let proj_ty = wrap_pi(param_doms.clone(), t_pi(name_params, result_ty));
        let id = g.add_axiom(
            &format!("{}.{}", name, fields[i].0),
            proj_ty,
            auto_vars.to_vec(),
        )?;
        proj_ids.push(id);
    }

    for i in 0..field_count {
        let params_shifted = params_in_ctx(param_count, field_count);
        let mut mk_args = params_shifted.clone();
        for j in 0..field_count {
            mk_args.push(t_var((field_count - 1 - j) as u32));
        }
        let mk_term = apply_terms(t_const(mk_id), &mk_args);
        let mut proj_args = params_shifted.clone();
        proj_args.push(mk_term);
        let proj_term = apply_terms(t_const(proj_ids[i]), &proj_args);
        let field_var = t_var((field_count - 1 - i) as u32);
        let field_ty = {
            let v = eval(g, &params_env(), &field_doms[i]);
            quote(g, param_count + field_count, &v)
        };
        let eq_ty = t_app(t_app(t_app(t_const(g.eq), field_ty), proj_term), field_var);
        let ax_ty = wrap_pi(
            param_doms.clone(),
            wrap_pi(shifted_field_doms.clone(), eq_ty),
        );
        g.add_axiom(
            &format!("{}.{}_mk", name, fields[i].0),
            ax_ty,
            auto_vars.to_vec(),
        )?;
    }

    let r_ty = apply_terms(t_const(name_id), &params_in_ctx(param_count, 0));
    let params_shifted = params_in_ctx(param_count, 1);
    let name_params = apply_terms(t_const(name_id), &params_shifted);
    let r_val = t_var(0);
    let mut mk_args = params_shifted.clone();
    for &pid in proj_ids.iter() {
        let mut proj_args = params_shifted.clone();
        proj_args.push(r_val.clone());
        let proj_term = apply_terms(t_const(pid), &proj_args);
        mk_args.push(proj_term);
    }
    let mk_term = apply_terms(t_const(mk_id), &mk_args);
    let eq_ty = t_app(t_app(t_app(t_const(g.eq), name_params), mk_term), r_val);
    let ax_ty = wrap_pi(param_doms.clone(), t_pi(r_ty, eq_ty));
    g.add_axiom(&format!("{}.eta", name), ax_ty, auto_vars.to_vec())?;

    Ok(())
}
