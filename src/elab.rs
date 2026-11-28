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

    pub fn infer(&mut self, e: &Expr) -> Result<(RTerm, Val)> {
        match e {
            Expr::Var(name) => {
                if let Some((idx, ty, _)) = self.lookup(name) {
                    return Ok((t_var(idx), ty));
                }
                if let Some(&id) = self.g.names.get(name) {
                    let ty = self.const_type(id);
                    return Ok((t_const(id), ty));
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
            Expr::By(Tactic::Exact(e)) => self.infer(e),
            Expr::By(_) => Err(Error::msg("cannot infer the type of a tactic proof")),
            Expr::Hole => Err(Error::msg("cannot infer the type of `_`")),
        }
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
            Expr::By(t) => self.check_tactic(t, expected),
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

    fn check_tactic(&mut self, t: &Tactic, expected: &Val) -> Result<RTerm> {
        match t {
            Tactic::Rfl => self.elab_rfl(expected),
            Tactic::Exact(e) => self.check(e, expected),
            Tactic::Assumption => {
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
        }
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
