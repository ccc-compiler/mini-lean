use crate::error::{Error, Result};

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    Nat(u64),
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Colon,
    ColEq,
    Arrow,
    FatArrow,
    Comma,
    Semicolon,
    Eq,
    Plus,
    Minus,
    Star,
    Slash,
    Caret,
    LeftArrow,
    Hash,
    Underscore,
    Def,
    Theorem,
    Example,
    Axiom,
    Fun,
    Let,
    Forall,
    By,
    Section,
    End,
    Variable,
    Structure,
    Inductive,
    Where,
    Match,
    With,
    Bar,
    Prop,
    Type,
    Eof,
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub line: usize,
    pub col: usize,
}

fn keyword(s: &str) -> Tok {
    match s {
        "def" => Tok::Def,
        "theorem" => Tok::Theorem,
        "example" => Tok::Example,
        "axiom" => Tok::Axiom,
        "fun" => Tok::Fun,
        "let" => Tok::Let,
        "forall" => Tok::Forall,
        "by" => Tok::By,
        "section" => Tok::Section,
        "end" => Tok::End,
        "variable" => Tok::Variable,
        "structure" => Tok::Structure,
        "inductive" => Tok::Inductive,
        "match" => Tok::Match,
        "with" => Tok::With,
        "where" => Tok::Where,
        "Prop" => Tok::Prop,
        "Type" => Tok::Type,
        "_" => Tok::Underscore,
        _ => Tok::Ident(s.to_string()),
    }
}

fn skip_block(
    chars: &[char],
    mut i: usize,
    mut line: usize,
    mut col: usize,
) -> Result<(usize, usize, usize)> {
    let mut depth = 1usize;
    i += 2;
    col += 2;
    while i < chars.len() {
        if chars[i] == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            depth += 1;
            i += 2;
            col += 2;
        } else if chars[i] == '-' && i + 1 < chars.len() && chars[i + 1] == '/' {
            depth -= 1;
            i += 2;
            col += 2;
            if depth == 0 {
                return Ok((line, col, i));
            }
        } else {
            if chars[i] == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
            i += 1;
        }
    }
    Err(Error::at(line, col, "unterminated block comment"))
}

pub fn lex(src: &str) -> Result<Vec<Token>> {
    let chars: Vec<char> = src.chars().collect();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut col = 1usize;
    let mut out: Vec<Token> = Vec::new();

    while i < chars.len() {
        let c = chars[i];

        if c == '\n' {
            line += 1;
            col = 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            col += 1;
            i += 1;
            continue;
        }

        // line comment
        if c == '-' && i + 1 < chars.len() && chars[i + 1] == '-' {
            i += 2;
            col += 2;
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
                col += 1;
            }
            continue;
        }

        // block comment
        if c == '/' && i + 1 < chars.len() && chars[i + 1] == '-' {
            let (nl, nc, ni) = skip_block(&chars, i, line, col)?;
            line = nl;
            col = nc;
            i = ni;
            continue;
        }

        let start_line = line;
        let start_col = col;

        // identifiers / keywords
        if c.is_alphabetic() || c == '_' {
            let mut s = String::new();
            while i < chars.len() {
                let ch = chars[i];
                if ch == '.' {
                    // namespace separator, only when followed by a letter
                    if i + 1 < chars.len() && (chars[i + 1].is_alphabetic() || chars[i + 1] == '_')
                    {
                        s.push('.');
                        i += 1;
                        col += 1;
                        continue;
                    }
                    break;
                }
                if ch.is_alphanumeric() || ch == '_' || ch == '\'' {
                    s.push(ch);
                    i += 1;
                    col += 1;
                } else {
                    break;
                }
            }
            out.push(Token {
                tok: keyword(&s),
                line: start_line,
                col: start_col,
            });
            continue;
        }

        // numerals
        if c.is_ascii_digit() {
            let mut n: u64 = 0;
            while i < chars.len() && chars[i].is_ascii_digit() {
                let d = chars[i].to_digit(10).unwrap() as u64;
                n = n
                    .checked_mul(10)
                    .and_then(|x| x.checked_add(d))
                    .ok_or_else(|| Error::at(start_line, start_col, "number literal too large"))?;
                i += 1;
                col += 1;
            }
            out.push(Token {
                tok: Tok::Nat(n),
                line: start_line,
                col: start_col,
            });
            continue;
        }

        macro_rules! single {
            ($t:expr) => {{
                out.push(Token {
                    tok: $t,
                    line: start_line,
                    col: start_col,
                });
                i += 1;
                col += 1;
            }};
        }

        match c {
            '(' => single!(Tok::LParen),
            ')' => single!(Tok::RParen),
            '|' => single!(Tok::Bar),
            '{' => single!(Tok::LBrace),
            '}' => single!(Tok::RBrace),
            '[' => single!(Tok::LBracket),
            ']' => single!(Tok::RBracket),
            ',' => single!(Tok::Comma),
            ';' => single!(Tok::Semicolon),
            '#' => single!(Tok::Hash),
            '+' => single!(Tok::Plus),
            '*' => single!(Tok::Star),
            '/' => single!(Tok::Slash),
            '^' => single!(Tok::Caret),
            '←' => single!(Tok::LeftArrow),
            '→' => single!(Tok::Arrow),
            '⇒' => single!(Tok::FatArrow),
            '∀' => single!(Tok::Forall),
            'λ' => single!(Tok::Fun),
            ':' => {
                if i + 1 < chars.len() && chars[i + 1] == '=' {
                    out.push(Token {
                        tok: Tok::ColEq,
                        line: start_line,
                        col: start_col,
                    });
                    i += 2;
                    col += 2;
                } else {
                    single!(Tok::Colon);
                }
            }
            '=' => {
                if i + 1 < chars.len() && chars[i + 1] == '>' {
                    out.push(Token {
                        tok: Tok::FatArrow,
                        line: start_line,
                        col: start_col,
                    });
                    i += 2;
                    col += 2;
                } else {
                    single!(Tok::Eq);
                }
            }
            '<' => {
                if i + 1 < chars.len() && chars[i + 1] == '-' {
                    out.push(Token {
                        tok: Tok::LeftArrow,
                        line: start_line,
                        col: start_col,
                    });
                    i += 2;
                    col += 2;
                } else {
                    return Err(Error::at(start_line, start_col, "unexpected character `<`"));
                }
            }
            '-' => {
                if i + 1 < chars.len() && chars[i + 1] == '>' {
                    out.push(Token {
                        tok: Tok::Arrow,
                        line: start_line,
                        col: start_col,
                    });
                    i += 2;
                    col += 2;
                } else {
                    single!(Tok::Minus);
                }
            }
            other => {
                return Err(Error::at(
                    start_line,
                    start_col,
                    format!("unexpected character `{}`", other),
                ));
            }
        }
    }

    out.push(Token {
        tok: Tok::Eof,
        line,
        col,
    });
    Ok(out)
}
