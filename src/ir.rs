//! Typed, pure terms. All identifiers except field names have already been freshened.

use std::fmt;

/// How to translate TypeScript's `number` type.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum NumberMode {
    /// JavaScript binary64 operations, including NaN and signed zero.
    #[default]
    Js,
    /// Model numbers as mathematical integers under an explicit assumption.
    Int,
    /// Reject all uses of `number`.
    Reject,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    BigInt,
    Number,
    Boolean,
    String,
    Record(String),
    List(Box<Type>),
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BigInt => f.write_str("bigint"),
            Self::Number => f.write_str("number"),
            Self::Boolean => f.write_str("boolean"),
            Self::String => f.write_str("string"),
            Self::Record(name) => f.write_str(name),
            Self::List(element) => write!(f, "{element}[]"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Record {
    pub name: String,
    pub fields: Vec<(String, Type)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binding {
    pub name: String,
    pub ty: Type,
}

#[derive(Clone, Debug)]
pub struct Definition {
    pub name: String,
    /// None denotes a constant. Some(empty) denotes a nullary function.
    pub params: Option<Vec<Binding>>,
    pub value: Expr,
}

#[derive(Clone, Debug, Default)]
pub struct Model {
    pub records: Vec<Record>,
    pub definitions: Vec<Definition>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    BigIntDiv,
    BigIntRem,
    BigIntPow,
    Concat,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
}

// Only these runtime functions can be called, never a source-supplied name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberUnaryOp {
    Neg,
    BitNot,
    IsNaN,
    IsFinite,
    IsInteger,
    IsSafeInteger,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumberBinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Lt,
    Le,
    Gt,
    Ge,
    LtInt,
    LeInt,
    GtInt,
    GeInt,
    StrictEq,
    SameValue,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Ushr,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub ty: Type,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(String),
    Binary64(u64),
    NumberUnary(NumberUnaryOp, Box<Expr>),
    NumberBinary(NumberBinaryOp, Box<Expr>, Box<Expr>),
    String(String),
    Bool(bool),
    Var(String),
    Call(String, Vec<Expr>),
    Unary(UnaryOp, Box<Expr>),
    Binary(BinaryOp, Box<Expr>, Box<Expr>),
    If {
        condition: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Let {
        binding: Binding,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Join {
        name: String,
        params: Vec<Binding>,
        continuation: Box<Expr>,
        body: Box<Expr>,
    },
    Record(Vec<(String, Expr)>),
    Get(Box<Expr>, String),
    List(Vec<Expr>),
    Length(Box<Expr>),
    Fold {
        list: Box<Expr>,
        accumulator: Binding,
        item: Binding,
        body: Box<Expr>,
    },
}

impl Expr {
    pub fn new(ty: Type, kind: ExprKind) -> Self {
        Self { ty, kind }
    }

    pub fn variable(binding: &Binding) -> Self {
        Self::new(binding.ty.clone(), ExprKind::Var(binding.name.clone()))
    }

    pub fn bind(binding: Binding, value: Expr, body: Expr) -> Self {
        if matches!(&body.kind, ExprKind::Var(name) if name == &binding.name) {
            return value;
        }
        Self::new(
            body.ty.clone(),
            ExprKind::Let {
                binding,
                value: Box::new(value),
                body: Box::new(body),
            },
        )
    }

    pub fn conditional(condition: Expr, yes: Expr, no: Expr) -> Self {
        Self::new(
            yes.ty.clone(),
            ExprKind::If {
                condition: Box::new(condition),
                yes: Box::new(yes),
                no: Box::new(no),
            },
        )
    }
}
