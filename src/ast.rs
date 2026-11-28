#[derive(Clone, Debug)]
pub enum Sort {
    Prop,
    Type(u32),
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub name: Option<String>,
    pub ty: Option<Expr>,
    pub implicit: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
}

impl BinOp {
    pub fn const_name(self) -> &'static str {
        match self {
            BinOp::Add => "Nat.add",
            BinOp::Sub => "Nat.sub",
            BinOp::Mul => "Nat.mul",
            BinOp::Div => "Nat.div",
            BinOp::Pow => "Nat.pow",
        }
    }
}

#[derive(Clone, Debug)]
pub struct RwRule {
    pub expr: Expr,
    pub reverse: bool,
}

#[derive(Clone, Debug)]
pub enum Tactic {
    Rfl,
    Exact(Box<Expr>),
    Assumption,
    /// `apply e`: fill the explicit arguments of `e` with holes and check
    /// the result against the goal.
    Apply(Box<Expr>),
    /// `have h : T := proof`: add a local proof to the context.
    Have {
        name: String,
        ty: Box<Expr>,
        body: Box<Expr>,
    },
    Rw(Vec<RwRule>),
    Symm,
}

#[derive(Clone, Debug)]
pub struct MatchArm {
    /// Name of the constructor this arm matches.
    pub ctor: String,
    /// Names bound to the constructor arguments.
    pub binders: Vec<String>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub enum Expr {
    Var(String),
    Sort(Sort),
    Lit(u64),
    App(Box<Expr>, Box<Expr>),
    Lam(Vec<Binder>, Box<Expr>),
    Pi(Vec<Binder>, Box<Expr>),
    Arrow(Box<Expr>, Box<Expr>),
    Eq(Box<Expr>, Box<Expr>),
    BinOp(BinOp, Box<Expr>, Box<Expr>),
    Let {
        name: Option<String>,
        ty: Option<Box<Expr>>,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    By(Vec<Tactic>),
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
    },
    Hole,
}

#[derive(Clone, Debug)]
pub enum Command {
    Def {
        name: String,
        binders: Vec<Binder>,
        ty: Option<Expr>,
        body: Expr,
    },
    Theorem {
        name: String,
        binders: Vec<Binder>,
        ty: Expr,
        body: Expr,
    },
    Example {
        binders: Vec<Binder>,
        ty: Expr,
        body: Expr,
    },
    Axiom {
        name: String,
        binders: Vec<Binder>,
        ty: Expr,
    },
    Check(Expr),
    Eval(Expr),
    Section(Option<String>),
    End(Option<String>),
    Variable(Vec<Binder>),
    Structure {
        name: String,
        params: Vec<Binder>,
        fields: Vec<(String, Expr)>,
    },
    Inductive {
        name: String,
        params: Vec<Binder>,
        ctors: Vec<(String, Expr)>,
    },
}
