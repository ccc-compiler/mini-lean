use std::rc::Rc;

use crate::core::*;

struct Pp {
    names: Vec<(usize, String)>,
    next: usize,
}

const PP_FRESH_BASE: usize = 1_000_000_000;

pub fn pp_value(g: &Global, v: &Val) -> String {
    let mut fresh = PP_FRESH_BASE;
    let start = max_free_level(g, v, &mut fresh);
    let mut ctx = Pp {
        names: Vec::new(),
        next: start,
    };
    pp(g, &mut ctx, v, 0)
}

/// One plus the largest free variable level in `v`, so that pretty-printing
/// binders can be assigned fresh levels above all free variables.
fn max_free_level(g: &Global, v: &Val, fresh: &mut usize) -> usize {
    match &**v {
        Value::Sort(_) | Value::Nat(_) => 0,
        Value::Meta(_) => 0,
        Value::QuotType(a, r) => max_free_level(g, a, fresh).max(max_free_level(g, r, fresh)),
        Value::QuotMk(a, r, x) => max_free_level(g, a, fresh)
            .max(max_free_level(g, r, fresh))
            .max(max_free_level(g, x, fresh)),
        Value::Induct(_, params) => params
            .iter()
            .map(|a| max_free_level(g, a, fresh))
            .max()
            .unwrap_or(0),
        Value::Ctor(_, _, args) => args
            .iter()
            .map(|a| max_free_level(g, a, fresh))
            .max()
            .unwrap_or(0),
        Value::Neutral(n) => max_free_neutral(g, n, fresh),
        Value::Pi(dom, cl, _) => {
            let d = max_free_level(g, dom, fresh);
            let f = Rc::new(Value::Neutral(Neutral::Var(*fresh)));
            *fresh += 1;
            let body = apply_closure(g, cl, f);
            d.max(max_free_level(g, &body, fresh))
        }
        Value::Lam(cl) => {
            let f = Rc::new(Value::Neutral(Neutral::Var(*fresh)));
            *fresh += 1;
            let body = apply_closure(g, cl, f);
            max_free_level(g, &body, fresh)
        }
    }
}

fn max_free_neutral(g: &Global, n: &Neutral, fresh: &mut usize) -> usize {
    match n {
        Neutral::Var(l) => {
            if *l >= PP_FRESH_BASE {
                0
            } else {
                *l + 1
            }
        }
        Neutral::App(f, x) => max_free_neutral(g, f, fresh).max(max_free_level(g, x, fresh)),
        Neutral::Const(_, args) => args
            .iter()
            .map(|a| max_free_level(g, a, fresh))
            .max()
            .unwrap_or(0),
    }
}

fn fresh(ctx: &mut Pp) -> (usize, String) {
    let lvl = ctx.next;
    ctx.next += 1;
    (lvl, format!("x{}", lvl))
}

fn lookup_name(ctx: &Pp, level: usize) -> String {
    for (l, n) in ctx.names.iter().rev() {
        if *l == level {
            return n.clone();
        }
    }
    format!("v{}", level)
}

fn format_sort(l: Level) -> String {
    match l {
        0 => "Prop".to_string(),
        1 => "Type".to_string(),
        n => format!("Type {}", n - 1),
    }
}

fn pp(g: &Global, ctx: &mut Pp, v: &Val, prec: u8) -> String {
    match &**v {
        Value::Sort(l) => format_sort(*l),
        Value::Nat(n) => n.to_string(),
        Value::Meta(i) => format!("?m{}", i),
        Value::QuotType(a, r) => {
            let mut s = "Quot".to_string();
            s.push(' ');
            s.push_str(&pp(g, ctx, a, 3));
            s.push(' ');
            s.push_str(&pp(g, ctx, r, 3));
            s
        }
        Value::QuotMk(a, r, x) => {
            let mut s = "Quot.mk".to_string();
            for v in [a, r, x] {
                s.push(' ');
                s.push_str(&pp(g, ctx, v, 3));
            }
            s
        }
        Value::Induct(id, params) => {
            let mut s = g.consts[*id].name.clone();
            for a in params {
                s.push(' ');
                s.push_str(&pp(g, ctx, a, 3));
            }
            s
        }
        Value::Ctor(id, _, args) => {
            let mut s = g.consts[*id].name.clone();
            for a in args {
                s.push(' ');
                s.push_str(&pp(g, ctx, a, 3));
            }
            s
        }
        Value::Neutral(n) => pp_neutral(g, ctx, n, prec),
        Value::Pi(dom, cl, _) => {
            let (lvl, name) = fresh(ctx);
            ctx.names.push((lvl, name.clone()));
            let body = apply_closure(g, cl, Rc::new(Value::Neutral(Neutral::Var(lvl))));
            let mut checker = 1_000_000_000usize;
            let dependent = occurs(g, &body, lvl, &mut checker);
            let body_s = pp(g, ctx, &body, 0);
            ctx.names.pop();
            let dom_s = pp(g, ctx, dom, 2);
            let s = if dependent {
                format!("({} : {}) → {}", name, dom_s, body_s)
            } else {
                format!("{} → {}", dom_s, body_s)
            };
            if prec > 1 {
                format!("({})", s)
            } else {
                s
            }
        }
        Value::Lam(cl) => {
            let (lvl, name) = fresh(ctx);
            ctx.names.push((lvl, name.clone()));
            let body = apply_closure(g, cl, Rc::new(Value::Neutral(Neutral::Var(lvl))));
            let body_s = pp(g, ctx, &body, 0);
            ctx.names.pop();
            let s = format!("fun {} => {}", name, body_s);
            if prec > 0 {
                format!("({})", s)
            } else {
                s
            }
        }
    }
}

fn flatten<'a>(n: &'a Neutral, out: &mut Vec<&'a Val>) -> &'a Neutral {
    match n {
        Neutral::App(f, x) => {
            let head = flatten(f, out);
            out.push(x);
            head
        }
        _ => n,
    }
}

fn pp_neutral(g: &Global, ctx: &mut Pp, n: &Neutral, prec: u8) -> String {
    let mut app_args: Vec<&Val> = Vec::new();
    let head = flatten(n, &mut app_args);

    let (head_s, mut args): (String, Vec<&Val>) = match head {
        Neutral::Var(l) => (lookup_name(ctx, *l), Vec::new()),
        Neutral::Const(c, cargs) => (g.consts[*c].name.clone(), cargs.iter().collect::<Vec<_>>()),
        Neutral::App(..) => unreachable!(),
    };
    args.extend(app_args);

    if args.is_empty() {
        return head_s;
    }
    let mut s = head_s;
    for a in args {
        s.push(' ');
        s.push_str(&pp(g, ctx, a, 3));
    }
    if prec > 2 {
        format!("({})", s)
    } else {
        s
    }
}

fn occurs(g: &Global, v: &Val, level: usize, fresh: &mut usize) -> bool {
    match &**v {
        Value::Sort(_) | Value::Nat(_) => false,
        Value::Meta(_) => false,
        Value::QuotType(a, r) => occurs(g, a, level, fresh) || occurs(g, r, level, fresh),
        Value::QuotMk(a, r, x) => {
            occurs(g, a, level, fresh) || occurs(g, r, level, fresh) || occurs(g, x, level, fresh)
        }
        Value::Induct(_, params) => params.iter().any(|a| occurs(g, a, level, fresh)),
        Value::Ctor(_, _, args) => args.iter().any(|a| occurs(g, a, level, fresh)),
        Value::Neutral(n) => occurs_neutral(g, n, level, fresh),
        Value::Pi(d, cl, _) => {
            if occurs(g, d, level, fresh) {
                return true;
            }
            let f = Rc::new(Value::Neutral(Neutral::Var(*fresh)));
            *fresh += 1;
            let body = apply_closure(g, cl, f);
            occurs(g, &body, level, fresh)
        }
        Value::Lam(cl) => {
            let f = Rc::new(Value::Neutral(Neutral::Var(*fresh)));
            *fresh += 1;
            let body = apply_closure(g, cl, f);
            occurs(g, &body, level, fresh)
        }
    }
}

fn occurs_neutral(g: &Global, n: &Neutral, level: usize, fresh: &mut usize) -> bool {
    match n {
        Neutral::Var(l) => *l == level,
        Neutral::App(f, x) => occurs_neutral(g, f, level, fresh) || occurs(g, x, level, fresh),
        Neutral::Const(_, args) => args.iter().any(|a| occurs(g, a, level, fresh)),
    }
}
