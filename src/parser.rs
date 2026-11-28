use crate::ast::*;
use crate::error::{Error, Result};
use crate::lexer::{Tok, Token};

pub struct Parser {
    toks: Vec<Token>,
    pos: usize,
}

impl Parser {
    pub fn new(toks: Vec<Token>) -> Parser {
        Parser { toks, pos: 0 }
    }

    fn peek(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn here(&self) -> (usize, usize) {
        let t = &self.toks[self.pos];
        (t.line, t.col)
    }

    fn bump(&mut self) -> Tok {
        let t = self.toks[self.pos].tok.clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == t {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: Tok, msg: &str) -> Result<()> {
        if self.peek() == &t {
            self.bump();
            Ok(())
        } else {
            let (l, c) = self.here();
            Err(Error::at(
                l,
                c,
                format!("{} (found {:?})", msg, self.peek()),
            ))
        }
    }

    fn ident(&mut self) -> Result<String> {
        match self.peek().clone() {
            Tok::Ident(s) => {
                self.bump();
                Ok(s)
            }
            other => {
                let (l, c) = self.here();
                Err(Error::at(
                    l,
                    c,
                    format!("expected identifier, found {:?}", other),
                ))
            }
        }
    }

    pub fn parse_program(&mut self) -> Result<Vec<Command>> {
        let mut cmds = Vec::new();
        while !matches!(self.peek(), Tok::Eof) {
            cmds.push(self.parse_command()?);
        }
        Ok(cmds)
    }

    fn parse_command(&mut self) -> Result<Command> {
        match self.peek().clone() {
            Tok::Def => {
                self.bump();
                let name = self.ident()?;
                let binders = self.parse_binders()?;
                let ty = if self.eat(&Tok::Colon) {
                    Some(self.parse_expr()?)
                } else {
                    None
                };
                self.expect(Tok::ColEq, "expected `:=`")?;
                let body = self.parse_expr()?;
                Ok(Command::Def {
                    name,
                    binders,
                    ty,
                    body,
                })
            }
            Tok::Theorem => {
                self.bump();
                let name = self.ident()?;
                let binders = self.parse_binders()?;
                self.expect(Tok::Colon, "expected `:`")?;
                let ty = self.parse_expr()?;
                self.expect(Tok::ColEq, "expected `:=`")?;
                let body = self.parse_expr()?;
                Ok(Command::Theorem {
                    name,
                    binders,
                    ty,
                    body,
                })
            }
            Tok::Example => {
                self.bump();
                let binders = self.parse_binders()?;
                self.expect(Tok::Colon, "expected `:`")?;
                let ty = self.parse_expr()?;
                self.expect(Tok::ColEq, "expected `:=`")?;
                let body = self.parse_expr()?;
                Ok(Command::Example { binders, ty, body })
            }
            Tok::Axiom => {
                self.bump();
                let name = self.ident()?;
                let binders = self.parse_binders()?;
                self.expect(Tok::Colon, "expected `:`")?;
                let ty = self.parse_expr()?;
                Ok(Command::Axiom { name, binders, ty })
            }
            Tok::Section => {
                self.bump();
                let name = match self.peek().clone() {
                    Tok::Ident(s) => {
                        self.bump();
                        Some(s)
                    }
                    _ => None,
                };
                Ok(Command::Section(name))
            }
            Tok::End => {
                self.bump();
                let name = match self.peek().clone() {
                    Tok::Ident(s) => {
                        self.bump();
                        Some(s)
                    }
                    _ => None,
                };
                Ok(Command::End(name))
            }
            Tok::Variable => {
                self.bump();
                let binders = self.parse_binders()?;
                if binders.is_empty() {
                    let (l, c) = self.here();
                    return Err(Error::at(l, c, "`variable` needs at least one binder"));
                }
                Ok(Command::Variable(binders))
            }
            Tok::Inductive => {
                self.bump();
                let name = self.ident()?;
                let params = self.parse_binders()?;
                self.expect(Tok::Where, "expected `where` after inductive name")?;
                self.expect(Tok::LBrace, "expected `{` after `where`")?;
                let mut ctors = Vec::new();
                loop {
                    if self.eat(&Tok::RBrace) {
                        break;
                    }
                    let cname = self.ident()?;
                    self.expect(Tok::Colon, "expected `:` in constructor")?;
                    let cty = self.parse_expr()?;
                    ctors.push((cname, cty));
                    if self.eat(&Tok::Comma) || self.eat(&Tok::Semicolon) {
                        continue;
                    }
                    self.expect(Tok::RBrace, "expected `}` after constructors")?;
                    break;
                }
                if ctors.is_empty() {
                    let (l, c) = self.here();
                    return Err(Error::at(l, c, "inductive needs at least one constructor"));
                }
                Ok(Command::Inductive {
                    name,
                    params,
                    ctors,
                })
            }
            Tok::Structure => {
                self.bump();
                let name = self.ident()?;
                let params = self.parse_binders()?;
                self.expect(Tok::Where, "expected `where` after structure name")?;
                self.expect(Tok::LBrace, "expected `{` after `where`")?;
                let mut fields = Vec::new();
                loop {
                    if self.eat(&Tok::RBrace) {
                        break;
                    }
                    let fname = self.ident()?;
                    self.expect(Tok::Colon, "expected `:` in structure field")?;
                    let fty = self.parse_expr()?;
                    fields.push((fname, fty));
                    if self.eat(&Tok::Comma) || self.eat(&Tok::Semicolon) {
                        continue;
                    }
                    self.expect(Tok::RBrace, "expected `}` after structure fields")?;
                    break;
                }
                if fields.is_empty() {
                    let (l, c) = self.here();
                    return Err(Error::at(l, c, "structure needs at least one field"));
                }
                Ok(Command::Structure {
                    name,
                    params,
                    fields,
                })
            }
            Tok::Hash => {
                self.bump();
                let name = self.ident()?;
                match name.as_str() {
                    "check" => Ok(Command::Check(self.parse_expr()?)),
                    "eval" => Ok(Command::Eval(self.parse_expr()?)),
                    other => {
                        let (l, c) = self.here();
                        Err(Error::at(l, c, format!("unknown directive `#{}`", other)))
                    }
                }
            }
            other => {
                let (l, c) = self.here();
                Err(Error::at(
                    l,
                    c,
                    format!("expected a command, found {:?}", other),
                ))
            }
        }
    }

    fn parse_binder_group(&mut self) -> Result<Vec<Binder>> {
        let (close, implicit) = match self.peek() {
            Tok::LParen => (Tok::RParen, false),
            Tok::LBrace => (Tok::RBrace, true),
            Tok::LBracket => (Tok::RBracket, true),
            _ => {
                let (l, c) = self.here();
                return Err(Error::at(l, c, "expected a binder group"));
            }
        };
        self.bump();

        let mut names: Vec<Option<String>> = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::Ident(s) => {
                    self.bump();
                    names.push(Some(s));
                }
                Tok::Underscore => {
                    self.bump();
                    names.push(None);
                }
                _ => break,
            }
        }
        if names.is_empty() {
            let (l, c) = self.here();
            return Err(Error::at(l, c, "binder group needs at least one name"));
        }
        self.expect(Tok::Colon, "expected `:` in binder")?;
        let ty = self.parse_expr()?;
        self.expect(close, "expected closing bracket")?;
        Ok(names
            .into_iter()
            .map(|name| Binder {
                name,
                ty: Some(ty.clone()),
                implicit,
            })
            .collect())
    }

    fn parse_binders(&mut self) -> Result<Vec<Binder>> {
        let mut out = Vec::new();
        while let Tok::LParen | Tok::LBrace | Tok::LBracket = self.peek() {
            out.extend(self.parse_binder_group()?);
        }
        Ok(out)
    }

    fn parse_forall(&mut self) -> Result<Expr> {
        self.bump(); // forall
        let mut binders = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::Comma => break,
                Tok::LParen | Tok::LBrace | Tok::LBracket => {
                    binders.extend(self.parse_binder_group()?);
                }
                Tok::Ident(s) => {
                    self.bump();
                    let ty = if self.eat(&Tok::Colon) {
                        Some(Box::new(self.parse_expr()?))
                    } else {
                        None
                    };
                    binders.push(Binder {
                        name: Some(s),
                        ty: ty.map(|b| *b),
                        implicit: false,
                    });
                }
                Tok::Underscore => {
                    self.bump();
                    let ty = if self.eat(&Tok::Colon) {
                        Some(Box::new(self.parse_expr()?))
                    } else {
                        None
                    };
                    binders.push(Binder {
                        name: None,
                        ty: ty.map(|b| *b),
                        implicit: false,
                    });
                }
                other => {
                    let (l, c) = self.here();
                    return Err(Error::at(
                        l,
                        c,
                        format!("expected `,` in forall, found {:?}", other),
                    ));
                }
            }
        }
        self.expect(Tok::Comma, "expected `,`")?;
        let body = self.parse_arrow()?;
        Ok(Expr::Pi(binders, Box::new(body)))
    }

    fn parse_expr(&mut self) -> Result<Expr> {
        if matches!(self.peek(), Tok::Let) {
            return self.parse_let();
        }
        self.parse_arrow()
    }

    fn parse_let(&mut self) -> Result<Expr> {
        self.bump(); // let
        let name = match self.peek().clone() {
            Tok::Ident(s) => {
                self.bump();
                Some(s)
            }
            Tok::Underscore => {
                self.bump();
                None
            }
            other => {
                let (l, c) = self.here();
                return Err(Error::at(
                    l,
                    c,
                    format!("expected a name after `let`, found {:?}", other),
                ));
            }
        };
        let ty = if self.eat(&Tok::Colon) {
            Some(Box::new(self.parse_expr()?))
        } else {
            None
        };
        self.expect(Tok::ColEq, "expected `:=` in let")?;
        let value = self.parse_expr()?;
        self.expect(Tok::Semicolon, "expected `;` in let")?;
        let body = self.parse_expr()?;
        Ok(Expr::Let {
            name,
            ty,
            value: Box::new(value),
            body: Box::new(body),
        })
    }

    fn parse_arrow(&mut self) -> Result<Expr> {
        if matches!(self.peek(), Tok::Forall) {
            return self.parse_forall();
        }

        // Try a dependent binder prefix: (x : A) (y : B) → C
        let save = self.pos;
        if matches!(self.peek(), Tok::LParen | Tok::LBrace | Tok::LBracket) {
            if let Ok(binders) = self.parse_binders() {
                if matches!(self.peek(), Tok::Arrow) {
                    self.bump();
                    let body = self.parse_arrow()?;
                    return Ok(Expr::Pi(binders, Box::new(body)));
                }
            }
            self.pos = save;
        }

        let lhs = self.parse_binop(0)?;
        if matches!(self.peek(), Tok::Arrow) {
            self.bump();
            let rhs = self.parse_arrow()?;
            return Ok(Expr::Arrow(Box::new(lhs), Box::new(rhs)));
        }
        Ok(lhs)
    }

    fn peek_binop(&self) -> Option<(BinOp, u8, bool)> {
        // (operator, precedence, right-associative)
        match self.peek() {
            Tok::Eq => Some((BinOp::Add, 0, false)), // placeholder, replaced by caller
            Tok::Plus => Some((BinOp::Add, 6, false)),
            Tok::Minus => Some((BinOp::Sub, 6, false)),
            Tok::Star => Some((BinOp::Mul, 7, false)),
            Tok::Slash => Some((BinOp::Div, 7, false)),
            Tok::Caret => Some((BinOp::Pow, 8, true)),
            _ => None,
        }
    }

    fn parse_binop(&mut self, min_prec: u8) -> Result<Expr> {
        let mut lhs = self.parse_app()?;
        loop {
            // equality is handled separately because it maps to Eq
            if matches!(self.peek(), Tok::Eq) && 3 >= min_prec {
                self.bump();
                let rhs = self.parse_binop(4)?;
                lhs = Expr::Eq(Box::new(lhs), Box::new(rhs));
                continue;
            }
            let (op, prec, right) = match self.peek_binop() {
                Some(x) => x,
                None => break,
            };
            if prec < min_prec {
                break;
            }
            self.bump();
            let next_min = if right { prec } else { prec + 1 };
            let rhs = self.parse_binop(next_min)?;
            lhs = Expr::BinOp(op, Box::new(lhs), Box::new(rhs));
        }
        Ok(lhs)
    }

    fn starts_atom(&self) -> bool {
        matches!(
            self.peek(),
            Tok::Ident(_)
                | Tok::Nat(_)
                | Tok::LParen
                | Tok::LBrace
                | Tok::Underscore
                | Tok::Prop
                | Tok::Type
                | Tok::Fun
                | Tok::By
                | Tok::Forall
        )
    }

    fn parse_app(&mut self) -> Result<Expr> {
        let mut e = self.parse_atom()?;
        while self.starts_atom() {
            let a = self.parse_atom()?;
            e = Expr::App(Box::new(e), Box::new(a));
        }
        Ok(e)
    }

    fn parse_atom(&mut self) -> Result<Expr> {
        match self.peek().clone() {
            Tok::Ident(s) => {
                self.bump();
                Ok(Expr::Var(s))
            }
            Tok::Nat(n) => {
                self.bump();
                Ok(Expr::Lit(n))
            }
            Tok::Prop => {
                self.bump();
                Ok(Expr::Sort(Sort::Prop))
            }
            Tok::Type => {
                self.bump();
                let n = match self.peek().clone() {
                    Tok::Nat(n) => {
                        self.bump();
                        n as u32
                    }
                    _ => 0,
                };
                Ok(Expr::Sort(Sort::Type(n)))
            }
            Tok::LParen => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect(Tok::RParen, "expected `)`")?;
                Ok(e)
            }
            Tok::LBrace => {
                self.bump();
                let e = self.parse_expr()?;
                self.expect(Tok::RBrace, "expected `}`")?;
                Ok(e)
            }
            Tok::Underscore => {
                self.bump();
                Ok(Expr::Hole)
            }
            Tok::Fun => self.parse_fun(),
            Tok::By => self.parse_by(),
            Tok::Match => self.parse_match(),
            Tok::Forall => self.parse_forall(),
            other => {
                let (l, c) = self.here();
                Err(Error::at(
                    l,
                    c,
                    format!("expected an expression, found {:?}", other),
                ))
            }
        }
    }

    fn parse_fun(&mut self) -> Result<Expr> {
        self.bump(); // fun
        let mut binders = Vec::new();
        loop {
            match self.peek().clone() {
                Tok::FatArrow => break,
                Tok::LParen | Tok::LBrace | Tok::LBracket => {
                    binders.extend(self.parse_binder_group()?);
                }
                Tok::Ident(s) => {
                    self.bump();
                    let ty = if self.eat(&Tok::Colon) {
                        Some(self.parse_expr()?)
                    } else {
                        None
                    };
                    binders.push(Binder {
                        name: Some(s),
                        ty,
                        implicit: false,
                    });
                }
                Tok::Underscore => {
                    self.bump();
                    let ty = if self.eat(&Tok::Colon) {
                        Some(self.parse_expr()?)
                    } else {
                        None
                    };
                    binders.push(Binder {
                        name: None,
                        ty,
                        implicit: false,
                    });
                }
                other => {
                    let (l, c) = self.here();
                    return Err(Error::at(
                        l,
                        c,
                        format!("expected `=>` in lambda, found {:?}", other),
                    ));
                }
            }
        }
        self.expect(Tok::FatArrow, "expected `=>`")?;
        let body = self.parse_expr()?;
        Ok(Expr::Lam(binders, Box::new(body)))
    }

    fn parse_match(&mut self) -> Result<Expr> {
        self.bump(); // match
        let scrutinee = self.parse_expr()?;
        self.expect(Tok::With, "expected `with` after match scrutinee")?;
        let mut arms = Vec::new();
        while self.eat(&Tok::Bar) {
            let ctor = self.ident()?;
            let mut binders = Vec::new();
            while let Tok::Ident(s) = self.peek().clone() {
                self.bump();
                binders.push(s);
            }
            self.expect(Tok::FatArrow, "expected `=>` in match arm")?;
            let body = self.parse_expr()?;
            arms.push(MatchArm {
                ctor,
                binders,
                body,
            });
        }
        if arms.is_empty() {
            let (l, c) = self.here();
            return Err(Error::at(l, c, "`match` needs at least one arm"));
        }
        Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        })
    }

    fn parse_by(&mut self) -> Result<Expr> {
        self.bump(); // by
        Ok(Expr::By(self.parse_tactic_seq()?))
    }

    /// A `;`-separated tactic sequence; stops at `|` so that `induction`
    /// branches can be parsed.
    fn parse_tactic_seq(&mut self) -> Result<Vec<Tactic>> {
        let mut tactics = Vec::new();
        loop {
            tactics.push(self.parse_tactic()?);
            if self.eat(&Tok::Semicolon) {
                continue;
            }
            break;
        }
        Ok(tactics)
    }

    fn parse_tactic(&mut self) -> Result<Tactic> {
        match self.peek().clone() {
            Tok::Ident(s) if s == "rfl" => {
                self.bump();
                Ok(Tactic::Rfl)
            }
            Tok::Ident(s) if s == "assumption" => {
                self.bump();
                Ok(Tactic::Assumption)
            }
            Tok::Ident(s) if s == "induction" || s == "cases" => {
                self.bump();
                let scrutinee = self.parse_expr()?;
                self.expect(Tok::With, "expected `with` after the induction target")?;
                let mut cases = Vec::new();
                while self.eat(&Tok::Bar) {
                    let ctor = self.ident()?;
                    let mut binders = Vec::new();
                    while let Tok::Ident(b) = self.peek().clone() {
                        self.bump();
                        binders.push(b);
                    }
                    self.expect(Tok::FatArrow, "expected `=>` in induction case")?;
                    let tactics = self.parse_tactic_seq()?;
                    cases.push(IndCase {
                        ctor,
                        binders,
                        tactics,
                    });
                }
                if cases.is_empty() {
                    let (l, c) = self.here();
                    return Err(Error::at(l, c, "`induction` needs at least one case"));
                }
                Ok(Tactic::Induction {
                    scrutinee: Box::new(scrutinee),
                    cases,
                })
            }
            Tok::Ident(s) if s == "have" => {
                self.bump();
                let name = self.ident()?;
                self.expect(Tok::Colon, "expected `:` after `have` name")?;
                let ty = self.parse_expr()?;
                self.expect(Tok::ColEq, "expected `:=` in `have`")?;
                let body = self.parse_expr()?;
                Ok(Tactic::Have {
                    name,
                    ty: Box::new(ty),
                    body: Box::new(body),
                })
            }
            Tok::Ident(s) if s == "apply" => {
                self.bump();
                let e = self.parse_expr()?;
                Ok(Tactic::Apply(Box::new(e)))
            }
            Tok::Ident(s) if s == "symm" => {
                self.bump();
                Ok(Tactic::Symm)
            }
            Tok::Ident(s) if s == "exact" => {
                self.bump();
                let e = self.parse_expr()?;
                Ok(Tactic::Exact(Box::new(e)))
            }
            Tok::Ident(s) if s == "rw" => {
                self.bump();
                self.expect(Tok::LBracket, "expected `[` after `rw`")?;
                let mut rules = Vec::new();
                loop {
                    if self.eat(&Tok::RBracket) {
                        break;
                    }
                    let reverse = self.eat(&Tok::LeftArrow);
                    let expr = self.parse_expr()?;
                    rules.push(RwRule { expr, reverse });
                    if self.eat(&Tok::Comma) {
                        continue;
                    }
                    self.expect(Tok::RBracket, "expected `]` after rewrite rules")?;
                    break;
                }
                if rules.is_empty() {
                    let (l, c) = self.here();
                    return Err(Error::at(l, c, "`rw` needs at least one rule"));
                }
                Ok(Tactic::Rw(rules))
            }
            other => {
                let (l, c) = self.here();
                Err(Error::at(l, c, format!("unknown tactic {:?}", other)))
            }
        }
    }
}

pub fn parse(toks: Vec<Token>) -> Result<Vec<Command>> {
    Parser::new(toks).parse_program()
}
