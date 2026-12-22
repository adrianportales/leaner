use super::{Builder, Control, Node, Result, declarations, strings, unsupported};

impl<'a> Builder<'a, '_> {
    fn transfer(&mut self, n: Node<'a>, step: bool) -> Result<()> {
        let name = n.child("label").map(Node::identifier).transpose()?;
        let destination = self
            .controls
            .iter()
            .rev()
            .find_map(|c| {
                if name.map_or(!c.unlabeled, |s| !c.labels.contains(&s)) {
                    return None;
                }
                if step { c.step } else { Some(c.exit) }
            })
            .ok_or_else(|| unsupported(n))?;
        self.escape(destination);
        Ok(())
    }

    fn while_loop(&mut self, n: Node<'a>, labels: Vec<&'a str>) -> Result<()> {
        let test = self.label();
        let step = self.label();
        let exit = self.label();
        let do_while = n.js_kind() == "DoWhileStatement";
        let mut per_iteration = vec![];
        self.enter();
        if let Some(init) = n.child("init") {
            if init.js_kind() == "VariableDeclaration" {
                if init.declaration_kind() != "var" {
                    self.lexical(init)?;
                }
                if init.declaration_kind() == "let" {
                    per_iteration = declarations::names(init)?;
                }
                self.declaration(init)?;
            } else {
                self.expression(init)?;
                self.emit(".pop");
            }
        }
        let copy = format!(".copy {}", strings(&per_iteration));
        if !per_iteration.is_empty() {
            self.emit(copy.clone());
        }
        self.mark(test);
        if !do_while && let Some(cond) = n.child("test") {
            self.expression(cond)?;
            self.jump(".branch .falsy", exit);
        }
        self.controls.push(Control {
            labels,
            unlabeled: true,
            exit: (exit, self.depth),
            step: Some((step, self.depth)),
        });
        self.statement(n.get("body"))?;
        self.controls.pop();
        self.mark(step);
        if !per_iteration.is_empty() {
            self.emit(copy);
        }
        if let Some(update) = n.child("update") {
            self.expression(update)?;
            self.emit(".pop");
        }
        if do_while {
            self.expression(n.get("test"))?;
            self.jump(".branch .truthy", test);
        } else {
            self.jump(".jump", test);
        }
        self.mark(exit);
        self.leave();
        Ok(())
    }

    fn for_each(&mut self, n: Node<'a>, labels: Vec<&'a str>) -> Result<()> {
        if n.await_loop() && !self.allow_await {
            return Err(unsupported(n));
        }
        self.uses_await |= n.await_loop();
        let lhs = n.get("left");
        let decl = lhs.js_kind() == "VariableDeclaration";
        let lexical = decl && lhs.declaration_kind() != "var";
        let target = if decl {
            lhs.list("declarations")
                .first()
                .ok_or_else(|| unsupported(lhs))?
                .get("id")
        } else {
            lhs
        };
        // The right side sees the uninitialized loop bindings. Body
        // closures save a different set of locations for each iteration.
        if lexical {
            self.enter();
            self.lexical(lhs)?;
        } else if decl && n.js_kind() == "ForInStatement" && self.script {
            // Annex B allows an initializer on var in non-strict for-in.
            self.declaration(lhs)?;
        }
        self.expression(n.get("right"))?;
        if lexical {
            self.leave();
        }
        let close = n.await_loop().then(|| self.label());
        if let Some(close) = close {
            self.jump(".asyncIterate", close);
        } else if n.js_kind() == "ForOfStatement" {
            self.emit(".iterate");
        } else {
            self.emit(".enumerate");
        }
        let exit = self.label();
        let step = self.label();
        self.controls.push(Control {
            labels,
            unlabeled: true,
            exit: (exit, self.depth),
            step: Some((step, self.depth + 1)),
        });
        self.depth += 1;
        self.mark(step);
        if close.is_some() {
            self.emit(".asyncNext");
            self.jump(".asyncDone", exit);
        } else {
            self.jump(".next", exit);
        }
        if lexical {
            self.enter();
            self.lexical(lhs)?;
        }
        self.pattern(target, lexical)?;
        self.statement(n.get("body"))?;
        if lexical {
            self.leave();
        }
        self.jump(".jump", step);
        if let Some(close) = close {
            self.mark(close);
            self.emit(".asyncClose");
            self.emit(".asyncClosed");
        }
        self.controls.pop();
        self.depth -= 1;
        self.mark(exit);
        Ok(())
    }

    fn switch(&mut self, n: Node<'a>, labels: Vec<&'a str>) -> Result<()> {
        self.expression(n.get("discriminant"))?;
        self.enter();
        let cases = n.list("cases");
        let items = cases
            .iter()
            .flat_map(|c| c.list("consequent"))
            .collect::<Vec<_>>();
        self.predeclare(&items, false)?;
        let exit = self.label();
        let targets = cases.iter().map(|_| self.label()).collect::<Vec<_>>();
        let mut default = exit;
        for (case, &target) in cases.iter().zip(&targets) {
            let Some(cond) = case.child("test") else {
                default = target;
                continue;
            };
            let next = self.label();
            self.emit(".dup 0");
            self.expression(cond)?;
            self.emit(".binary .strictEq");
            self.jump(".branch .falsy", next);
            self.emit(".pop");
            self.jump(".jump", target);
            self.mark(next);
        }
        self.emit(".pop");
        self.jump(".jump", default);
        self.controls.push(Control {
            labels,
            unlabeled: true,
            exit: (exit, self.depth),
            step: None,
        });
        for (case, target) in cases.iter().zip(targets) {
            self.mark(target);
            for s in case.list("consequent") {
                self.statement(s)?;
            }
        }
        self.controls.pop();
        self.mark(exit);
        self.leave();
        Ok(())
    }

    fn try_statement(&mut self, n: Node<'a>) -> Result<()> {
        let after = self.label();
        let cleanup = self.label();
        let catch = self.label();
        let normal = self.label();
        if n.has("finalizer") {
            self.jump(".finallyAt", cleanup);
            self.depth += 1;
        }
        if n.has("handler") {
            self.jump(".catchAt", catch);
            self.depth += 1;
        }
        self.statement(n.get("block"))?;
        if let Some(c) = n.child("handler") {
            self.leave();
            self.jump(".jump", normal);
            self.mark(catch);
            self.enter();
            if let Some(pattern) = c.child("param") {
                for name in declarations::names(pattern)? {
                    self.reserve(name, true);
                }
                self.pattern(pattern, true)?;
                if !self.strict && pattern.js_kind() == "Identifier" {
                    self.emit(format!(
                        ".simpleCatch {}",
                        super::quote(pattern.identifier()?)
                    ));
                }
            } else {
                self.emit(".pop");
            }
            self.statement(c.get("body"))?;
            self.leave();
        }
        self.mark(normal);
        if let Some(f) = n.child("finalizer") {
            // Normal completion also runs finally. At the handler entry
            // its pending-completion record occupies the same depth.
            self.escape((after, self.depth - 1));
            self.mark(cleanup);
            self.statement(f)?;
            self.emit(".resume");
            self.depth -= 1;
        }
        self.mark(after);
        Ok(())
    }

    fn if_branch(&mut self, n: Node<'a>) -> Result<()> {
        if n.js_kind() == "FunctionDeclaration" {
            // B.3.3 treats a bare declaration as a one-statement block.
            self.enter();
            self.predeclare(&[n], false)?;
            self.statement(n)?;
            self.leave();
            Ok(())
        } else {
            self.statement(n)
        }
    }

    pub(super) fn statement(&mut self, mut n: Node<'a>) -> Result<()> {
        let mut labels = vec![];
        while n.js_kind() == "LabeledStatement" {
            labels.push(n.get("label").identifier()?);
            n = n.get("body");
        }
        if self.completion
            && matches!(
                n.js_kind(),
                "ForStatement"
                    | "ForInStatement"
                    | "ForOfStatement"
                    | "WhileStatement"
                    | "DoWhileStatement"
                    | "IfStatement"
                    | "TryStatement"
                    | "SwitchStatement"
                    | "WithStatement"
            )
        {
            self.emit(".resetResult");
        }
        match n.js_kind() {
            "ForStatement" | "DoWhileStatement" | "WhileStatement" => self.while_loop(n, labels)?,
            "ForOfStatement" | "ForInStatement" => self.for_each(n, labels)?,
            "SwitchStatement" => self.switch(n, labels)?,
            _ if !labels.is_empty() => {
                let exit = self.label();
                self.controls.push(Control {
                    labels,
                    unlabeled: false,
                    exit: (exit, self.depth),
                    step: None,
                });
                self.statement(n)?;
                self.controls.pop();
                self.mark(exit);
            }
            "Directive" if self.completion => {
                self.expression(n.get("expression"))?;
                self.emit(".expressionResult");
            }
            "Directive" | "EmptyStatement" | "DebuggerStatement" => {}
            "FunctionDeclaration" => {
                if let Some(name) = self.legacy.publish.get(&n.span().0) {
                    let name = super::quote(name);
                    if self.eval_body {
                        self.emit(format!(".read {name}"));
                        self.emit(format!(".evalWrite {name}"));
                    } else {
                        self.emit(format!(".publishBlock {name}"));
                    }
                }
            }
            "WithStatement" => {
                self.expression(n.get("object"))?;
                self.enter();
                self.emit(".openWith");
                self.statement(n.get("body"))?;
                self.leave();
            }
            "ClassDeclaration" => {
                self.class(n, "default", false)?;
                let binding = declarations::function_name(n)?;
                self.emit(format!(".init {}", super::quote(binding)));
            }
            "ExportNamedDeclaration" => {
                if let Some(decl) = n.child("declaration") {
                    self.statement(decl)?;
                }
            }
            "ExportDefaultDeclaration" => {
                let d = n.get("declaration");
                if matches!(d.js_kind(), "FunctionDeclaration" | "ClassDeclaration") {
                    self.statement(d)?;
                } else {
                    self.named(d, "default")?;
                    self.emit(".init \"*default*\"");
                }
            }
            "BlockStatement" => {
                self.enter();
                let items = n.list("body");
                self.predeclare(&items, false)?;
                for s in items {
                    self.statement(s)?;
                }
                self.leave();
            }
            "ExpressionStatement" => {
                self.expression(n.get("expression"))?;
                self.emit(if self.completion {
                    ".expressionResult"
                } else {
                    ".pop"
                });
            }
            "VariableDeclaration" => self.declaration(n)?,
            "ReturnStatement" | "ThrowStatement" => {
                if let Some(v) = n.child("argument") {
                    self.expression(v)?;
                    if self.async_generator && n.js_kind() == "ReturnStatement" {
                        self.emit(".awaitValue");
                        self.emit(".resumeYield");
                    }
                } else {
                    self.emit(super::UNDEFINED);
                }
                self.emit(if n.js_kind() == "ReturnStatement" {
                    ".ret"
                } else {
                    ".raise"
                });
            }
            "IfStatement" => {
                let alt = self.label();
                let done = self.label();
                self.expression(n.get("test"))?;
                self.jump(".branch .falsy", alt);
                self.if_branch(n.get("consequent"))?;
                self.jump(".jump", done);
                self.mark(alt);
                if let Some(other) = n.child("alternate") {
                    self.if_branch(other)?;
                }
                self.mark(done);
            }
            "TryStatement" => self.try_statement(n)?,
            "BreakStatement" | "ContinueStatement" => {
                self.transfer(n, n.js_kind() == "ContinueStatement")?
            }
            _ => return Err(unsupported(n)),
        }
        Ok(())
    }
}
