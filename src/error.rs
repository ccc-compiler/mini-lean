use std::fmt;

pub type Result<T> = std::result::Result<T, Error>;

#[derive(Debug, Clone)]
pub struct Error {
    pub line: usize,
    pub col: usize,
    pub msg: String,
}

impl Error {
    pub fn at(line: usize, col: usize, msg: impl Into<String>) -> Error {
        Error {
            line,
            col,
            msg: msg.into(),
        }
    }

    pub fn msg(msg: impl Into<String>) -> Error {
        Error {
            line: 1,
            col: 1,
            msg: msg.into(),
        }
    }

    /// Prepend context to the error message.
    pub fn prepend(mut self, prefix: &str) -> Error {
        self.msg = format!("{} {}", prefix, self.msg);
        self
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.col, self.msg)
    }
}

impl std::error::Error for Error {}
