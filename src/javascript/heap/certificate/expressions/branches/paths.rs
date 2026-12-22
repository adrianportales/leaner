//! Render the mathematical theorem without re-parsing generated code.
//! Each let is retained to avoid exponential substitution. Path tests
//! and results are also rendered as a proposed Lean tree. A second
//! kernel equality checks that tree, including all test expressions.

use super::{Body, CERT, Exit, Expr, HEAP, Signature, comparison};

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Int,
    Bool,
}

impl Kind {
    fn ty(self) -> &'static str {
        match self {
            Self::Int => "Int",
            Self::Bool => "Bool",
        }
    }

    fn constructor(self) -> &'static str {
        match self {
            Self::Int => "integer",
            Self::Bool => "boolean",
        }
    }

    fn goal(self, how: Exit, call: &str, value: &str) -> String {
        let relation = match how {
            Exit::Return => "Returns",
            Exit::Throw => "Throws",
        };
        let scalar = match self {
            Self::Int => format!("(.prim (.bigint {value}))"),
            Self::Bool => format!("(.bool {value})"),
        };
        format!("{HEAP}.{relation} {call} {scalar}")
    }
}

#[derive(Clone, PartialEq)]
enum Atom {
    Integer(String),
    Boolean(String),
    Proposition(String),
}

impl Atom {
    fn kind(&self) -> Kind {
        match self {
            Self::Integer(_) => Kind::Int,
            _ => Kind::Bool,
        }
    }

    fn term(&self) -> String {
        match self {
            Self::Integer(v) | Self::Boolean(v) => v.clone(),
            Self::Proposition(p) => format!("(decide ({p}))"),
        }
    }

    fn test(&self) -> Self {
        if let Self::Integer(x) = self {
            Self::Proposition(format!("({x} : Int) ≠ 0"))
        } else {
            self.clone()
        }
    }

    fn condition(&self) -> &str {
        match self {
            Self::Proposition(p) | Self::Boolean(p) | Self::Integer(p) => p,
        }
    }
}

enum Plan<T> {
    Leaf(T),
    TypeError,
    Test(Atom, Box<Self>, Box<Self>),
    Local(String, Box<Self>),
}

impl<T> Plan<T> {
    fn test(guard: &Atom, yes: Self, no: Self) -> Self {
        Self::Test(guard.test(), Box::new(yes), Box::new(no))
    }

    fn bind<U>(self, f: &mut impl FnMut(T) -> Plan<U>) -> Plan<U> {
        match self {
            Self::Leaf(x) => f(x),
            Self::TypeError => Plan::TypeError,
            Self::Test(b, yes, no) => Plan::Test(b, Box::new(yes.bind(f)), Box::new(no.bind(f))),
            Self::Local(name, rest) => Plan::Local(name, Box::new(rest.bind(f))),
        }
    }
}

impl Expr<'_> {
    fn paths(&self, env: &[Kind]) -> Plan<Atom> {
        match self {
            Self::Integer(n) => Plan::Leaf(Atom::Integer(n.clone())),
            Self::Boolean(b) => Plan::Leaf(Atom::Boolean(b.to_string())),
            Self::Ref(_, i) => {
                let name = format!("ts_v{i}");
                Plan::Leaf(match env[*i] {
                    Kind::Int => Atom::Integer(name),
                    Kind::Bool => Atom::Boolean(name),
                })
            }
            Self::Unary(raw, a) => a.paths(env).bind(&mut |x| match *raw {
                "+" => Plan::TypeError,
                "!" => Plan::Leaf(Atom::Boolean(format!("(!{})", x.test().term()))),
                _ => Plan::Leaf(Atom::Integer(format!("(-{})", x.term()))),
            }),
            Self::Binary(raw, a, b) => a.paths(env).bind(&mut |x| {
                let rhs = b.paths(env);
                match *raw {
                    "&&" => Plan::test(&x, rhs, Plan::Leaf(x.clone())),
                    "||" => Plan::test(&x, Plan::Leaf(x.clone()), rhs),
                    _ => rhs.bind(&mut |y| {
                        let (left, right) = (x.term(), y.term());
                        if let Some((_, op)) = comparison(raw) {
                            Plan::Leaf(Atom::Proposition(format!("({left} : Int) {op} {right}")))
                        } else {
                            Plan::Leaf(Atom::Integer(format!("({left} {raw} {right})")))
                        }
                    }),
                }
            }),
            Self::Choose(test, yes, no) => test
                .paths(env)
                .bind(&mut |x| Plan::test(&x, yes.paths(env), no.paths(env))),
        }
    }
}

impl Body<'_> {
    fn paths(&self, env: &mut Vec<Kind>) -> Plan<(Exit, Atom)> {
        match self {
            Self::Finish(how, e) => e.paths(env).bind(&mut |x| Plan::Leaf((*how, x))),
            Self::Local(_, _, init, rest) => init.paths(env).bind(&mut |x| {
                let i = env.len();
                let binding = format!("let ts_v{i} : {} := {}", x.kind().ty(), x.term());
                env.push(x.kind());
                let tail = rest.paths(env);
                env.pop();
                Plan::Local(binding, Box::new(tail))
            }),
            Self::If(test, yes, no, _) => test
                .paths(env)
                .bind(&mut |x| Plan::test(&x, yes.paths(env), no.paths(env))),
            Self::Block(inner) => inner.paths(env),
        }
    }
}

impl Plan<(Exit, Atom)> {
    fn uniform(&self) -> Option<(Exit, Kind)> {
        match self {
            Self::Leaf((how, x)) => Some((*how, x.kind())),
            Self::TypeError => None,
            Self::Test(_, yes, no) => {
                let a = yes.uniform()?;
                (a == no.uniform()?).then_some(a)
            }
            Self::Local(_, rest) => rest.uniform(),
        }
    }

    // A single Boolean short circuit can be rendered directly with
    // Lean's Boolean operators, justified by the indicated theorem.
    fn predicate(&self) -> Option<(String, &'static str)> {
        let Self::Test(test @ Atom::Proposition(_), yes, no) = self else {
            return None;
        };
        let (Self::Leaf((_, a)), Self::Leaf((_, b))) = (&**yes, &**no) else {
            return None;
        };
        match (a == test, b == test) {
            (true, false) => Some((
                format!("({} || {})", a.term(), b.term()),
                "_root_.ite_then_decide_self",
            )),
            (false, true) => Some((
                format!("({} && {})", b.term(), a.term()),
                "_root_.ite_else_decide_self",
            )),
            _ => None,
        }
    }

    // The first term is a proof witness, the second the user-facing
    // conclusion. With a common exit, the latter is just its value.
    fn render(
        &self,
        call: &str,
        uniform: bool,
        depth: usize,
        parent: Option<(&Atom, bool)>,
    ) -> (String, String, bool) {
        let indent = "  ".repeat(depth);
        match self {
            Self::Leaf((how, x)) => {
                let v = x.term();
                if uniform {
                    (format!("(.leaf {v})"), v, false)
                } else {
                    let tag = x.kind().constructor();
                    (
                        format!("(.leaf (.finish .{} (.{tag} {v})))", how.name()),
                        x.kind().goal(*how, call, &v),
                        false,
                    )
                }
            }
            Self::TypeError => (
                "(.leaf (.failed .typeError))".into(),
                format!("{CERT}.Arithmetic.ThrowsTypeError {call}"),
                false,
            ),
            Self::Test(test, yes, no) => {
                let (a, x, left) = yes.render(call, uniform, depth + 1, Some((test, true)));
                let (b, y, right) = no.render(call, uniform, depth + 1, Some((test, false)));
                let known = parent.filter(|(previous, _)| *previous == test);
                let goal = match known {
                    Some((_, true)) => x,
                    Some((_, false)) => y,
                    None => format!(
                        "(if {} then\n{indent}  {x}\n{indent}else\n{indent}  {y})",
                        test.condition()
                    ),
                };
                (
                    format!("(.test {}\n{indent}  {a}\n{indent}  {b})", test.term()),
                    goal,
                    left || right || known.is_some(),
                )
            }
            Self::Local(binding, rest) => {
                let (a, x, repeated) = rest.render(call, uniform, depth, None);
                (
                    format!("({binding};\n{indent}{a})"),
                    format!("({binding};\n{indent}{x})"),
                    repeated,
                )
            }
        }
    }
}

pub(super) fn theorem(body: &Body<'_>, signature: &Signature, arity: usize) -> String {
    let plan = body.paths(&mut vec![Kind::Int; arity]);
    let Signature {
        name,
        binders,
        values,
        call,
        refl,
    } = signature;
    let uni = plan.uniform();
    let (tree, mut answer, repeated) = plan.render(call, uni.is_some(), 4, None);
    let mut lemmas = String::new();
    if repeated {
        lemmas = format!(",\n      {CERT}.Control.retestYes, {CERT}.Control.retestNo");
    } else if matches!(uni, Some((_, Kind::Bool)))
        && let Some((goal, lemma)) = plan.predicate()
    {
        answer = goal;
        lemmas = format!(", {lemma}");
    }
    let (method, reduce, goal) = if let Some((how, kind)) = uni {
        (
            format!(
                "uniform [{values}] {refl} .{} {CERT}.Branches.Scalar.{}",
                how.name(),
                kind.constructor()
            ),
            "run",
            kind.goal(how, call, &answer),
        )
    } else {
        (format!("mixed [{values}] {refl}"), "holds", answer)
    };
    format!(
        "{binders}:\n    {goal} := by
  simpa only [{CERT}.Branches.Tree.{reduce}, {CERT}.Control.post,
      {CERT}.Control.value, _root_.decide_eq_true_eq{lemmas}] using
    ({name}_correct.{method}
        {tree} (by heap_refl))"
    )
}
