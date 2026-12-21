//! Annex B.3.2 and B.3.3. Find exactly the non-strict block functions
//! whose declaration could be replaced by a var statement at this point.
//! The block binding is always instantiated. Eligible declarations also
//! copy their current value into the variable environment when reached.
use super::{HashSet, Node, Result, declarations};
use std::collections::BTreeMap;

#[derive(Default)]
pub(super) struct Legacy<'a> {
    /// Use source offsets for deterministic declaration order.
    pub(super) publish: BTreeMap<usize, &'a str>,
    barriers: HashSet<&'a str>,
}

impl<'a> Legacy<'a> {
    pub(super) fn collect(items: &[Node<'a>], formals: &[Node<'a>]) -> Result<Self> {
        let mut plan = Self::default();
        for &formal in formals {
            plan.barriers.extend(declarations::names(formal)?);
        }
        plan.list(items, true)?;
        Ok(plan)
    }

    fn protect(&mut self, n: Node<'a>, added: &mut Vec<&'a str>) -> Result<()> {
        for name in declarations::names(n)? {
            if self.barriers.insert(name) {
                added.push(name);
            }
        }
        Ok(())
    }

    fn restore(&mut self, added: Vec<&str>) {
        for name in added {
            self.barriers.remove(name);
        }
    }

    fn register(&mut self, n: Node<'a>) -> Result<()> {
        if n.generator() || n.asynchronous() {
            return Ok(());
        }
        let name = declarations::function_name(n)?;
        if !self.barriers.contains(name) {
            self.publish.insert(n.span().0, name);
        }
        Ok(())
    }

    fn list(&mut self, items: &[Node<'a>], body: bool) -> Result<()> {
        let mut added = vec![];
        for &n in items {
            if n.js_kind() == "ClassDeclaration"
                || n.js_kind() == "VariableDeclaration" && n.declaration_kind() != "var"
            {
                self.protect(n, &mut added)?;
            }
        }
        if !body {
            // Replacing this declaration removes its own lexical name.
            // Other lexically nested blocks must still see that name.
            for &item in items {
                let n = declarations::unlabel(item);
                if n.js_kind() == "FunctionDeclaration" {
                    self.register(n)?;
                }
            }
            for &item in items {
                let n = declarations::unlabel(item);
                if n.js_kind() == "FunctionDeclaration" {
                    self.protect(n, &mut added)?;
                }
            }
        }
        for &n in items {
            self.visit(n)?;
        }
        self.restore(added);
        Ok(())
    }

    fn visit(&mut self, n: Node<'a>) -> Result<()> {
        match n.js_kind() {
            "BlockStatement" => self.list(&n.list("body"), false)?,
            "SwitchStatement" => {
                let items = n
                    .list("cases")
                    .into_iter()
                    .flat_map(|c| c.list("consequent"))
                    .collect::<Vec<_>>();
                self.list(&items, false)?;
            }
            "IfStatement" => {
                for child in [n.child("consequent"), n.child("alternate")]
                    .into_iter()
                    .flatten()
                {
                    if child.js_kind() == "FunctionDeclaration" {
                        self.register(child)?;
                    } else {
                        self.visit(child)?;
                    }
                }
            }
            "TryStatement" => {
                self.visit(n.get("block"))?;
                if let Some(handler) = n.child("handler") {
                    let mut added = vec![];
                    // B.3.4 permits var to repeat a simple catch parameter.
                    if let Some(p) = handler.child("param")
                        && p.js_kind() != "Identifier"
                    {
                        self.protect(p, &mut added)?;
                    }
                    self.visit(handler.get("body"))?;
                    self.restore(added);
                }
                if let Some(finally) = n.child("finalizer") {
                    self.visit(finally)?;
                }
            }
            "ForStatement" | "ForOfStatement" | "ForInStatement" => {
                let mut added = vec![];
                if let Some(init) = n.child("init").or_else(|| n.child("left"))
                    && init.js_kind() == "VariableDeclaration"
                    && init.declaration_kind() != "var"
                {
                    self.protect(init, &mut added)?;
                }
                self.visit(n.get("body"))?;
                self.restore(added);
            }
            "LabeledStatement" | "WithStatement" | "WhileStatement" | "DoWhileStatement" => {
                self.visit(n.get("body"))?
            }
            _ => {}
        }
        Ok(())
    }
}
