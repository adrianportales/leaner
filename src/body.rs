//! Lower statements in source order, then compose their continuations in reverse.

use std::collections::HashSet;

use crate::Result;
use crate::ast::Node;
use crate::expressions::{Body, Local};
use crate::ir::{Binding, Definition, Expr, ExprKind, Type};
use crate::types::expect;

#[derive(Default)]
struct Flow {
    steps: Vec<Step>,
    can_return: bool,
    terminates: bool,
    // Only writes to outer locals escape this flow. Local names are already
    // fresh, so marking declarations as seen excludes them from the write set.
    seen: HashSet<String>,
    writes: Vec<Binding>,
}

enum Step {
    Bind(Binding, Expr),
    Return(Expr),
    Branch {
        condition: Expr,
        yes: Vec<Step>,
        no: Vec<Step>,
        tail: Tail,
    },
}

enum Tail {
    Neither,
    Then,
    Else,
    Both { name: String, params: Vec<Binding> },
}

impl Flow {
    fn write(&mut self, binding: &Binding) {
        if self.seen.insert(binding.name.clone()) {
            self.writes.push(binding.clone());
        }
    }

    fn assign(&mut self, binding: Binding, value: Expr) {
        self.write(&binding);
        self.steps.push(Step::Bind(binding, value));
    }
}

impl Tail {
    // Move the suffix into its only continuing branch. If both branches
    // continue, share the suffix via a function taking the latest writes.
    fn conditional(
        self,
        condition: Expr,
        yes: Vec<Step>,
        no: Vec<Step>,
        rest: Option<Expr>,
    ) -> Expr {
        let combine = |a, b| Expr::conditional(condition, wrap(yes, a), wrap(no, b));
        match self {
            Self::Neither => combine(None, None),
            Self::Then => combine(rest, None),
            Self::Else => combine(None, rest),
            Self::Both { name, params } => {
                let continuation = rest.expect("continuing branch");
                // A variable already denotes the latest value, e.g. a fold accumulator.
                if matches!(continuation.kind, ExprKind::Var(_)) {
                    return combine(Some(continuation.clone()), Some(continuation));
                }
                let args = params.iter().map(Expr::variable).collect();
                let call = Expr::new(continuation.ty.clone(), ExprKind::Call(name.clone(), args));
                let body = combine(Some(call.clone()), Some(call));
                Expr::new(
                    body.ty.clone(),
                    ExprKind::Join {
                        name,
                        params,
                        continuation: Box::new(continuation),
                        body: Box::new(body),
                    },
                )
            }
        }
    }
}

fn wrap(steps: Vec<Step>, mut rest: Option<Expr>) -> Expr {
    for step in steps.into_iter().rev() {
        rest = Some(match step {
            Step::Return(value) => value,
            Step::Bind(binding, value) => {
                Expr::bind(binding, value, rest.expect("continuing statement"))
            }
            Step::Branch {
                condition,
                yes,
                no,
                tail,
            } => tail.conditional(condition, yes, no, rest),
        });
    }
    rest.expect("all function paths return or have a continuation")
}

impl<'a> Body<'_, 'a> {
    pub(crate) fn function(&mut self, name: String, node: Node<'a>) -> Result<Definition> {
        if node.kind() == "ArrowFunction" {
            node.modifiers(&[])?;
        }
        if node.has("typeParameters") || node.has("asteriskToken") || !node.has("body") {
            return Err(node.unsupported("Expected a concrete, non-generic, synchronous function."));
        }
        let mut params = Vec::new();
        for param in node.list("parameters") {
            let id = param.get("name");
            if param.has("questionToken")
                || param.has("dotDotDotToken")
                || param.has("initializer")
                || !param.has("type")
                || (id.kind() == "Identifier" && id.text() == "this")
            {
                return Err(param.unsupported(
                    "Each parameter requires an explicit type, with no defaults, rest, or this parameter.",
                ));
            }
            let ty = self.module.types.read(param.get("type"))?;
            params.push(self.declare(id, ty, false)?);
        }
        self.returns = node
            .child("type")
            .map(|ty| self.module.types.read(ty))
            .transpose()?;
        let body = node.get("body");
        let value = if body.kind() == "Block" {
            let flow = self.flow(body)?;
            if !flow.terminates {
                return Err(body.reject("L400", "All paths must return a value."));
            }
            wrap(flow.steps, None)
        } else {
            self.expression(body, self.returns.clone().as_ref())?
        };
        Ok(Definition {
            name,
            params: Some(params),
            value,
        })
    }

    fn declare(&mut self, id: Node<'a>, ty: Type, mutable: bool) -> Result<Binding> {
        let name = self.names.allocate(id.identifier()?, &self.module.names);
        let binding = Binding { name, ty };
        self.locals.insert(
            id.symbol()?,
            Local {
                binding: binding.clone(),
                mutable,
            },
        );
        Ok(binding)
    }

    fn flow(&mut self, stmt: Node<'a>) -> Result<Flow> {
        let mut flow = Flow::default();
        self.statement(stmt, &mut flow)?;
        Ok(flow)
    }

    // Even a flat statement list can produce a deep chain of nested Lean lets.
    fn count_step(&mut self, node: Node<'a>) -> Result<()> {
        self.steps += 1;
        if self.steps > 1024 {
            return Err(node.limit());
        }
        Ok(())
    }

    fn statement(&mut self, stmt: Node<'a>, flow: &mut Flow) -> Result<()> {
        if flow.terminates {
            return Err(stmt.reject("L401", "Unreachable statement after a return."));
        }
        match stmt.kind() {
            "Block" => {
                for child in stmt.list("statements") {
                    self.statement(child, flow)?;
                }
            }
            "EmptyStatement" => {}
            "ReturnStatement" => {
                if self.loop_depth != 0 {
                    return Err(stmt.unsupported("A fold cannot return early."));
                }
                let expr = stmt
                    .child("expression")
                    .ok_or_else(|| stmt.unsupported("A return value is required."))?;
                let value = self.expression(expr, self.returns.clone().as_ref())?;
                self.returns.get_or_insert_with(|| value.ty.clone());
                flow.steps.push(Step::Return(value));
                flow.can_return = true;
                flow.terminates = true;
            }
            "VariableStatement" => {
                stmt.modifiers(&[])?;
                let list = stmt.get("declarationList");
                let mutable = match list.declaration_kind() {
                    "let" => true,
                    "const" => false,
                    _ => return Err(stmt.unsupported("Use const or let.")),
                };
                for decl in list.list("declarations") {
                    self.count_step(decl)?;
                    let init = decl
                        .child("initializer")
                        .ok_or_else(|| decl.unsupported("Every local must have an initializer."))?;
                    let ty = decl
                        .child("type")
                        .map(|ty| self.module.types.read(ty))
                        .transpose()?;
                    let value = self.expression(init, ty.as_ref())?;
                    let binding = self.declare(decl.get("name"), value.ty.clone(), mutable)?;
                    flow.seen.insert(binding.name.clone());
                    flow.steps.push(Step::Bind(binding, value));
                }
            }
            "ExpressionStatement" if stmt.get("expression").kind() == "BinaryExpression" => {
                self.count_step(stmt)?;
                self.assignment(stmt.get("expression"), flow)?;
            }
            "IfStatement" => {
                self.count_step(stmt)?;
                self.branch(stmt, flow)?;
            }
            "ForOfStatement" => {
                self.count_step(stmt)?;
                self.fold(stmt, flow)?;
            }
            _ => return Err(stmt.unexpected()),
        }
        Ok(())
    }

    fn assignment(&mut self, expr: Node<'a>, flow: &mut Flow) -> Result<()> {
        let token = expr.get("operatorToken");
        let op = token.text();
        if !matches!(
            op,
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>=" | ">>>="
        ) {
            return Err(token.unsupported("Expected an assignment to a local let binding."));
        }
        let left = expr.get("left");
        left.identifier()?;
        let binding = self
            .locals
            .get(&left.symbol()?)
            .filter(|local| local.mutable)
            .ok_or_else(|| left.unsupported("Assignment requires a local let binding."))?
            .binding
            .clone();
        let mut value = self.expression(expr.get("right"), Some(&binding.ty))?;
        if op != "=" {
            value = self.binary(token, &op[..op.len() - 1], Expr::variable(&binding), value)?;
        }
        flow.assign(binding, value);
        Ok(())
    }

    fn branch(&mut self, stmt: Node<'a>, flow: &mut Flow) -> Result<()> {
        let condition = self.expression(stmt.get("expression"), Some(&Type::Boolean))?;
        let yes = self.flow(stmt.get("thenStatement"))?;
        let no = stmt
            .child("elseStatement")
            .map(|s| self.flow(s))
            .transpose()?
            .unwrap_or_default();
        let mut writes = yes.writes;
        writes.extend(
            no.writes
                .into_iter()
                .filter(|b| !yes.seen.contains(&b.name)),
        );
        let can_return = yes.can_return || no.can_return;
        // A single updated variable is the join value. Keep the suffix outside
        // the conditional so successive updates remain at the same indentation.
        if !can_return && let [binding] = writes.as_slice() {
            let next = Expr::variable(binding);
            let value = Expr::conditional(
                condition,
                wrap(yes.steps, Some(next.clone())),
                wrap(no.steps, Some(next)),
            );
            flow.assign(binding.clone(), value);
            return Ok(());
        }
        for binding in &writes {
            flow.write(binding);
        }
        flow.can_return |= can_return;
        flow.terminates = yes.terminates && no.terminates;
        let tail = match (yes.terminates, no.terminates) {
            (true, true) => Tail::Neither,
            (false, true) => Tail::Then,
            (true, false) => Tail::Else,
            (false, false) => Tail::Both {
                name: self.names.join(),
                params: writes,
            },
        };
        flow.steps.push(Step::Branch {
            condition,
            yes: yes.steps,
            no: no.steps,
            tail,
        });
        Ok(())
    }

    fn fold(&mut self, stmt: Node<'a>, flow: &mut Flow) -> Result<()> {
        let init = stmt.get("initializer");
        let declarations = init.list("declarations");
        if stmt.has("awaitModifier")
            || init.kind() != "VariableDeclarationList"
            || init.declaration_kind() != "const"
            || declarations.len() != 1
        {
            return Err(stmt.unsupported("Expected for (const item of array)."));
        }
        let source = stmt.get("expression");
        let list = self.expression(source, None)?;
        let Type::List(element) = &list.ty else {
            return Err(source.unsupported("Expected an array."));
        };
        let decl = declarations[0];
        if decl.has("type") || decl.has("initializer") {
            return Err(decl.unexpected());
        }
        let item = self.declare(decl.get("name"), *element.clone(), false)?;
        self.loop_depth += 1;
        let step = self.flow(stmt.get("statement"))?;
        self.loop_depth -= 1;
        let [accumulator] = step.writes.as_slice() else {
            return Err(stmt.reject(
                "L402",
                "A for-of fold must update exactly one outer let binding.",
            ));
        };
        let body = wrap(step.steps, Some(Expr::variable(accumulator)));
        expect(stmt, &body.ty, Some(&accumulator.ty))?;
        let value = Expr::new(
            accumulator.ty.clone(),
            ExprKind::Fold {
                list: Box::new(list),
                accumulator: accumulator.clone(),
                item,
                body: Box::new(body),
            },
        );
        flow.assign(accumulator.clone(), value);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::{CompileOptions, compile};

    #[test]
    fn shared_suffix_receives_each_outer_write_once_in_source_order() {
        let source = "
            function f(flag: boolean) {
                let x = 0n, y = 1n;
                if (flag) {
                    y += 1n;
                    x += y;
                    { let y = 2n; y += 3n; }
                } else {
                    x += 2n;
                }
                return x - y;
            }
        ";
        let code = compile(source, &CompileOptions::default()).unwrap();
        assert!(code.contains("let «ts_join2» («y» : Int) («x» : Int) : Int :="));
        assert_eq!(code.matches("(«ts_join2» «y» «x»)").count(), 2);
        assert_eq!(code.matches("(«x» - «y»)").count(), 1);
    }

    #[test]
    fn shadowed_local_is_not_a_fold_accumulator() {
        let source = "
            function f(xs: bigint[]) {
                let x = 0n;
                for (const v of xs) { let x = 1n; x += v; }
                return x;
            }
        ";
        let errors = compile(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "L402");
    }
}
