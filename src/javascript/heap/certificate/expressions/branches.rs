//! A branching witness has two separately checked parts. The proposed
//! syntax must equal Lean's parse of the bytes. The conditional statement
//! of the result theorem must also equal the source evaluator's whole
//! decision tree, including branches that are never taken.

use super::{CERT, HEAP, MAX_LOCALS, MAX_NESTING, Reader, Signature, numeral, operator};

mod paths;

#[cfg(test)]
mod tests;

// The kernel checks both arms of each symbolic decision. Limit both
// leaves and total expanded syntax, since a long straight-line suffix
// must be checked once for every path reaching it.
const MAX_PATHS: usize = 16;
const MAX_EXPANDED_NODES: usize = 192;

struct Cost {
    paths: usize,
    nodes: usize,
}

impl Cost {
    const ONE: Self = Self { paths: 1, nodes: 1 };

    // Each input path now visits one more node.
    fn step(self) -> Self {
        self.then(Self::ONE)
    }

    fn then(self, tail: Self) -> Self {
        Self {
            paths: self.paths * tail.paths,
            nodes: self.nodes + self.paths * tail.nodes,
        }
    }

    fn or(self, other: Self) -> Self {
        Self {
            paths: self.paths + other.paths,
            nodes: self.nodes + other.nodes,
        }
    }

    fn bounded(self) -> Option<Self> {
        (self.paths <= MAX_PATHS && self.nodes <= MAX_EXPANDED_NODES).then_some(self)
    }
}

pub(super) fn trigger(token: &str) -> bool {
    matches!(token, "if" | "?" | "&&" | "||") || comparison(token).is_some()
}

fn comparison(token: &str) -> Option<(&'static str, &'static str)> {
    Some(match token {
        "<" => ("lt", "<"),
        "<=" => ("le", "≤"),
        ">" => ("gt", ">"),
        ">=" => ("ge", "≥"),
        "==" => ("eq", "="),
        "!=" => ("ne", "≠"),
        "===" => ("strictEq", "="),
        "!==" => ("strictNe", "≠"),
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq)]
enum Sort {
    Int,
    Bool,
    Either,
}

impl Sort {
    fn join(self, rhs: Self) -> Self {
        if self == rhs { self } else { Self::Either }
    }
}

enum Expr<'a> {
    Integer(String),
    Boolean(bool),
    Ref(&'a str, usize),
    Unary(&'a str, Box<Self>),
    Binary(&'a str, Box<Self>, Box<Self>),
    Choose(Box<Self>, Box<Self>, Box<Self>),
}

impl Expr<'_> {
    fn syntax(&self) -> String {
        match self {
            Self::Integer(n) => format!("(.literal {n})"),
            Self::Boolean(b) => format!("(.boolean {b})"),
            Self::Ref(name, _) => format!("(.ref \"{name}\")"),
            Self::Unary(raw, e) => {
                let op = match *raw {
                    "!" => "logicalNot",
                    "+" => "plus",
                    _ => "minus",
                };
                format!("(.unary .{op} {})", e.syntax())
            }
            Self::Binary(raw, a, b) => {
                let op = if let Some(op) = operator(raw) {
                    format!(".arithmetic .{op}")
                } else if let Some((op, _)) = comparison(raw) {
                    format!(".compare .{op}")
                } else {
                    format!(".logical {}", *raw == "&&")
                };
                format!("(.binary ({op}) {} {})", a.syntax(), b.syntax())
            }
            Self::Choose(test, yes, no) => {
                format!(
                    "(.choose {} {} {})",
                    test.syntax(),
                    yes.syntax(),
                    no.syntax()
                )
            }
        }
    }

    fn check(&self, env: &[Sort]) -> Option<(Sort, Cost)> {
        let (ty, cost) = match self {
            Self::Integer(_) => (Sort::Int, Cost::ONE),
            Self::Boolean(_) => (Sort::Bool, Cost::ONE),
            Self::Ref(_, i) => (*env.get(*i)?, Cost::ONE),
            Self::Unary(raw, a) => {
                let (ty, cost) = a.check(env)?;
                if *raw == "!" {
                    (Sort::Bool, cost.step())
                } else if ty == Sort::Int {
                    (Sort::Int, cost.step())
                } else {
                    return None;
                }
            }
            Self::Binary(raw, a, b) => {
                let (left, m) = a.check(env)?;
                let (right, n) = b.check(env)?;
                if matches!(*raw, "&&" | "||") {
                    (left.join(right), m.step().then(Cost::ONE.or(n)))
                } else if left == Sort::Int && right == Sort::Int {
                    (
                        if comparison(raw).is_some() {
                            Sort::Bool
                        } else {
                            Sort::Int
                        },
                        m.then(n).step(),
                    )
                } else {
                    return None;
                }
            }
            Self::Choose(test, a, b) => {
                let (_, tests) = test.check(env)?;
                let (left, m) = a.check(env)?;
                let (right, n) = b.check(env)?;
                (left.join(right), tests.step().then(m.or(n)))
            }
        };
        Some((ty, cost.bounded()?))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Exit {
    Return,
    Throw,
}

impl Exit {
    fn name(self) -> &'static str {
        match self {
            Self::Return => "normal",
            Self::Throw => "abrupt",
        }
    }
}

enum Body<'a> {
    Finish(Exit, Expr<'a>),
    Local(&'a str, bool, Expr<'a>, Box<Self>),
    If(Expr<'a>, Box<Self>, Box<Self>, bool),
    Block(Box<Self>),
}

impl Body<'_> {
    fn syntax(&self) -> String {
        match self {
            Self::Finish(how, e) => format!("(.finish .{} {})", how.name(), e.syntax()),
            Self::Local(name, writable, e, rest) => {
                format!(
                    "(.localVar \"{name}\" {writable} {}\n        {})",
                    e.syntax(),
                    rest.syntax()
                )
            }
            Self::If(test, yes, no, alternative) => format!(
                "(.branch {}\n        {}\n        {} {alternative})",
                test.syntax(),
                yes.syntax(),
                no.syntax()
            ),
            Self::Block(inner) => format!("(.block {})", inner.syntax()),
        }
    }

    fn check(&self, env: &mut Vec<Sort>) -> Option<Cost> {
        let cost = match self {
            Self::Finish(_, e) => e.check(env)?.1.step(),
            Self::Local(_, _, init, rest) => {
                let (sort, init_cost) = init.check(env)?;
                env.push(sort);
                let more = rest.check(env)?;
                env.pop();
                init_cost.step().then(more)
            }
            Self::If(test, yes, no, _) => test
                .check(env)?
                .1
                .step()
                .then(yes.check(env)?.or(no.check(env)?)),
            Self::Block(inner) => Cost::ONE.then(inner.check(env)?),
        };
        cost.bounded()
    }
}

impl<'a> Reader<'a> {
    fn condition_operand(&mut self, depth: usize) -> Option<Expr<'a>> {
        if depth > MAX_NESTING {
            return None;
        }
        let raw = self.tokens.next()?.raw;
        if raw == "(" {
            let inner = self.condition(depth + 1)?;
            self.require(")")?;
            return Some(inner);
        }
        self.node()?;
        match raw {
            "!" | "+" | "-" => Some(Expr::Unary(
                raw,
                Box::new(self.condition_operand(depth + 1)?),
            )),
            "true" | "false" => Some(Expr::Boolean(raw == "true")),
            _ if raw.as_bytes().first()?.is_ascii_digit() => Some(Expr::Integer(numeral(raw)?)),
            _ => Some(Expr::Ref(
                raw,
                self.bindings.iter().position(|s| *s == raw)?,
            )),
        }
    }

    fn operators(&mut self, depth: usize, level: usize) -> Option<Expr<'a>> {
        const LEVELS: &[&[&str]] = &[
            &["||"],
            &["&&"],
            &["==", "!=", "===", "!=="],
            &["<", ">", "<=", ">="],
            &["+", "-"],
            &["*"],
        ];
        let Some(ops) = LEVELS.get(level) else {
            return self.condition_operand(depth);
        };
        let mut expr = self.operators(depth, level + 1)?;
        while self.peek().is_some_and(|op| ops.contains(&op)) {
            let raw = self.tokens.next()?.raw;
            self.node()?;
            let rhs = self.operators(depth, level + 1)?;
            expr = Expr::Binary(raw, Box::new(expr), Box::new(rhs));
        }
        Some(expr)
    }

    fn condition(&mut self, depth: usize) -> Option<Expr<'a>> {
        let test = self.operators(depth, 0)?;
        if !self.take("?") {
            return Some(test);
        }
        self.node()?;
        let yes = self.condition(depth + 1)?;
        self.require(":")?;
        let no = self.condition(depth + 1)?;
        Some(Expr::Choose(Box::new(test), Box::new(yes), Box::new(no)))
    }

    fn terminator(&mut self) -> Option<()> {
        (self.take(";") || self.peek() == Some("}") || self.tokens.as_slice().first()?.newline)
            .then_some(())
    }

    fn statements(&mut self, single: bool, depth: usize, locals: &mut usize) -> Option<Body<'a>> {
        if depth > MAX_NESTING {
            return None;
        }
        let original = self.bindings.len();
        let mut declarations = Vec::new();
        if !single {
            while let Some(kind @ ("const" | "let")) = self.peek() {
                self.tokens.next();
                loop {
                    *locals += 1;
                    if *locals > MAX_LOCALS {
                        return None;
                    }
                    let name = self.name()?;
                    self.require("=")?;
                    let init = self.condition(0)?;
                    declarations.push((name, kind == "let", init));
                    self.bindings.push(name);
                    if !self.take(",") {
                        break;
                    }
                }
                self.terminator()?;
            }
        }
        let mut body = match self.tokens.next()?.raw {
            "{" => {
                let inner = self.statements(false, depth + 1, locals)?;
                self.require("}")?;
                Body::Block(Box::new(inner))
            }
            "if" => {
                self.require("(")?;
                let test = self.condition(0)?;
                self.require(")")?;
                let yes = self.statements(true, depth + 1, locals)?;
                let alternative = self.take("else");
                if single && !alternative {
                    return None;
                }
                let no = self.statements(alternative, depth + 1, locals)?;
                Body::If(test, Box::new(yes), Box::new(no), alternative)
            }
            raw @ ("return" | "throw") => {
                if self.tokens.as_slice().first()?.newline {
                    return None;
                }
                let e = self.condition(0)?;
                self.terminator()?;
                Body::Finish(
                    if raw == "return" {
                        Exit::Return
                    } else {
                        Exit::Throw
                    },
                    e,
                )
            }
            _ => return None,
        };
        self.bindings.truncate(original);
        for (name, writable, init) in declarations.into_iter().rev() {
            body = Body::Local(name, writable, init, Box::new(body));
        }
        Some(body)
    }
}

pub(super) fn propose(
    mut reader: Reader<'_>,
    source: &str,
    start: usize,
    name: &str,
    params: &[String],
) -> Option<String> {
    let mut locals = 0;
    let body = reader.statements(false, 0, &mut locals)?;
    let length = reader.require("}")? + 1 - start;
    if reader.tokens.any(|t| t.raw != ";") {
        return None;
    }
    body.check(&mut vec![Sort::Int; params.len()])?;
    let shape = format!(
        "⟨\"{name}\", [{}],\n        {}, {start}, {length}⟩",
        params.join(", "),
        body.syntax()
    );
    let signature = Signature::new(name, params.len());
    let result = paths::theorem(&body, &signature, params.len());
    Some(signature.certificate(source, "Control", &shape, &result))
}
