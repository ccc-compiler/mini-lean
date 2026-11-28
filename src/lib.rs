pub mod ast;
pub mod core;
pub mod elab;
pub mod error;
pub mod lexer;
pub mod parser;
pub mod pretty;

use std::path::Path;

use ast::Command;
use core::Global;
use elab::{check_expr, elab_axiom_type, elab_definition, elab_theorem};
use error::Result;
use pretty::pp_value;

/// Run a complete source file, returning any `#check` / `#eval` output lines.
pub fn run_source(src: &str) -> Result<Vec<String>> {
    let toks = lexer::lex(src)?;
    let cmds = parser::parse(toks)?;
    let mut g = Global::new();
    let mut out = Vec::new();
    for cmd in &cmds {
        if let Some(line) = exec_command(&mut g, cmd)? {
            out.push(line);
        }
    }
    Ok(out)
}

/// Run a file from disk.
pub fn run_file(path: impl AsRef<Path>) -> Result<Vec<String>> {
    let src = std::fs::read_to_string(path).map_err(|e| error::Error::msg(e.to_string()))?;
    run_source(&src)
}

fn exec_command(g: &mut Global, cmd: &Command) -> Result<Option<String>> {
    match cmd {
        Command::Def {
            name,
            binders,
            ty,
            body,
        } => {
            let (tyterm, bodyterm) = elab_definition(g, binders, ty.as_ref(), body)?;
            g.add_def(name, tyterm, bodyterm)?;
            Ok(None)
        }
        Command::Theorem {
            name,
            binders,
            ty,
            body,
        } => {
            let (tyterm, bodyterm) = elab_theorem(g, binders, ty, body)?;
            g.add_def(name, tyterm, bodyterm)?;
            Ok(None)
        }
        Command::Example { binders, ty, body } => {
            let _ = elab_theorem(g, binders, ty, body)?;
            Ok(None)
        }
        Command::Axiom { name, binders, ty } => {
            let tyterm = elab_axiom_type(g, binders, ty)?;
            g.add_axiom(name, tyterm)?;
            Ok(None)
        }
        Command::Check(e) => {
            let ty = {
                let (_, ty) = check_expr(g, e)?;
                ty
            };
            Ok(Some(pp_value(g, &ty)))
        }
        Command::Eval(e) => {
            let v = {
                let (t, _) = check_expr(g, e)?;
                core::eval(g, &core::Env::new(), &t)
            };
            Ok(Some(pp_value(g, &v)))
        }
    }
}
