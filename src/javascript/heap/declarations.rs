use super::{Builder, HashSet, Job, Node, Result, UNDEFINED, quote, strings, unsupported};

pub(in crate::javascript) fn function_name(n: Node<'_>) -> Result<&str> {
    Ok(n.child("id")
        .map(Node::identifier)
        .transpose()?
        .unwrap_or("*default*"))
}

pub(in crate::javascript) fn names(n: Node<'_>) -> Result<Vec<&str>> {
    let mut result = vec![];
    match n.js_kind() {
        "Identifier" => result.push(n.identifier()?),
        "AssignmentPattern" => result.extend(names(n.get("left"))?),
        "RestElement" => result.extend(names(n.get("argument"))?),
        "ArrayPattern" => {
            for item in n.list("elements") {
                result.extend(names(item)?);
            }
        }
        "ObjectPattern" => {
            for p in n.list("properties") {
                result.extend(names(p.child("value").unwrap_or(p))?);
            }
        }
        "VariableDeclaration" => {
            for d in n.list("declarations") {
                result.extend(names(d.get("id"))?);
            }
        }
        "FunctionDeclaration" | "ClassDeclaration" => result.push(function_name(n)?),
        "Elision" => {}
        _ => return Err(unsupported(n)),
    }
    Ok(result)
}

pub(super) fn unlabel(mut s: Node<'_>) -> Node<'_> {
    while s.js_kind() == "LabeledStatement" {
        s = s.get("body");
    }
    s
}

fn item(s: Node<'_>) -> Option<Node<'_>> {
    match s.js_kind() {
        "ExportDefaultDeclaration" | "ExportNamedDeclaration" => s.child("declaration"),
        _ => Some(unlabel(s)),
    }
}

fn variables<'a>(s: Node<'a>, out: &mut Vec<&'a str>) -> Result<()> {
    let Some(s) = item(s) else { return Ok(()) };
    match s.js_kind() {
        "VariableDeclaration" if s.declaration_kind() == "var" => out.extend(names(s)?),
        "BlockStatement" => {
            for child in s.list("body") {
                variables(child, out)?;
            }
        }
        "SwitchStatement" => {
            for case in s.list("cases") {
                for child in case.list("consequent") {
                    variables(child, out)?;
                }
            }
        }
        "TryStatement" => {
            variables(s.get("block"), out)?;
            if let Some(catch) = s.child("handler") {
                variables(catch.get("body"), out)?;
            }
            if let Some(finally) = s.child("finalizer") {
                variables(finally, out)?;
            }
        }
        "IfStatement" => {
            variables(s.get("consequent"), out)?;
            if let Some(alt) = s.child("alternate") {
                variables(alt, out)?;
            }
        }
        "ForStatement" | "ForOfStatement" | "ForInStatement" | "WhileStatement"
        | "DoWhileStatement" | "LabeledStatement" | "WithStatement" => {
            if let Some(start) = s.child("init").or_else(|| s.child("left")) {
                variables(start, out)?;
            }
            variables(s.get("body"), out)?;
        }
        _ => {}
    }
    Ok(())
}

fn uses_arguments(n: Node) -> bool {
    match n.js_kind() {
        "Identifier" => matches!(n.text(), "arguments" | "eval"),
        "FunctionDeclaration" | "FunctionExpression" => false,
        _ => n.children().any(uses_arguments),
    }
}

pub(super) fn direct_eval(n: Node) -> bool {
    n.js_kind() == "CallExpression"
        && !n.optional()
        && n.get("callee").js_kind() == "Identifier"
        && n.get("callee").text() == "eval"
}

fn uses_eval(n: Node) -> bool {
    match n.js_kind() {
        "FunctionDeclaration"
        | "FunctionExpression"
        | "ArrowFunctionExpression"
        | "ClassDeclaration"
        | "ClassExpression" => false,
        _ => direct_eval(n) || n.children().any(uses_eval),
    }
}

fn ordered(names: &HashSet<&str>) -> String {
    let mut list = names.iter().copied().collect::<Vec<_>>();
    list.sort_unstable();
    strings(&list)
}

fn parameter_effects(n: Node) -> bool {
    n.js_kind() == "AssignmentPattern" || n.computed() || n.children().any(parameter_effects)
}

impl<'a> Builder<'a, '_> {
    pub(super) fn reserve(&mut self, name: &str, writable: bool) {
        self.emit(format!(".reserve {} {writable}", quote(name)));
    }

    pub(super) fn lexical(&mut self, decl: Node<'a>) -> Result<()> {
        for name in names(decl)? {
            self.reserve(name, decl.declaration_kind() != "const");
        }
        Ok(())
    }

    fn parameters(&mut self, job: &Job<'a>) -> Result<HashSet<&'a str>> {
        let params = job.node.list("params");
        let mut seen = HashSet::new();
        for &param in &params {
            for name in names(param)? {
                if seen.insert(name) {
                    self.reserve(name, true);
                }
            }
        }
        let actuals = !seen.contains("arguments")
            && !matches!(job.form, "arrow" | "asyncArrow")
            && job.node.children().any(uses_arguments);
        let mapped = actuals && !self.strict && params.iter().all(|p| p.js_kind() == "Identifier");
        if actuals {
            seen.insert("arguments");
            self.reserve("arguments", true);
            if !mapped {
                self.emit(".actuals");
                self.emit(".init \"arguments\"");
            }
        }
        if !self.strict && params.iter().copied().any(uses_eval) {
            // Eval during parameter initialization cannot declare a var
            // over a parameter. The implicit arguments binding is mutable.
            let mut blocked = seen.clone();
            if actuals {
                blocked.remove("arguments");
            }
            let implicit = if actuals { &["arguments"][..] } else { &[] };
            self.emit(format!(
                ".evalScope {} {}",
                strings(implicit),
                ordered(&blocked)
            ));
        }
        let mut initialized = HashSet::new();
        for (i, &param) in params.iter().enumerate() {
            if param.js_kind() == "RestElement" {
                self.emit(format!(".rest {i}"));
                self.pattern(param.get("argument"), true)?;
            } else {
                self.emit(format!(".param {i}"));
                // Only simple non-strict formals permit duplicate names.
                let first = param.js_kind() != "Identifier" || initialized.insert(param.text());
                self.pattern(param, first)?;
            }
        }
        if mapped {
            let formal = params.into_iter().map(Node::text).collect::<Vec<_>>();
            self.emit(format!(".mapped {}", strings(&formal)));
            self.emit(".init \"arguments\"");
        }
        Ok(seen)
    }

    fn globals(&mut self, items: &[Node<'a>]) -> Result<()> {
        let mut lexical = Vec::new();
        let mut functions = Vec::new();
        let mut vars = Vec::new();
        let mut seen = HashSet::new();
        for &s in items.iter().rev() {
            let s = unlabel(s);
            if s.js_kind() == "FunctionDeclaration" {
                let name = function_name(s)?;
                if seen.insert(name) {
                    functions.push(name)
                }
            }
        }
        functions.reverse();
        for &s in items {
            if s.js_kind() == "ClassDeclaration"
                || (s.js_kind() == "VariableDeclaration" && s.declaration_kind() != "var")
            {
                lexical.extend(names(s)?);
            }
            variables(s, &mut vars)?;
        }
        vars.retain(|name| seen.insert(*name));
        // Annex B creates the extra global var properties before the
        // ordinary function and variable properties.
        let extra = self
            .legacy
            .publish
            .values()
            .copied()
            .filter(|name| seen.insert(*name))
            .collect::<Vec<_>>();
        if !extra.is_empty() {
            self.emit(format!(".globals [] [] {}", strings(&extra)));
        }
        if !lexical.is_empty() || !functions.is_empty() || !vars.is_empty() {
            self.emit(format!(
                ".globals {} {} {}",
                strings(&lexical),
                strings(&functions),
                strings(&vars)
            ));
        }
        Ok(())
    }

    // Hoist var through control flow, stopping at nested functions and
    // classes. Closures created in parameter initializers retain the distinct
    // parameter environment, even when a body var repeats a parameter name.
    fn vars(
        &mut self,
        items: &[Node<'a>],
        params: &HashSet<&'a str>,
        split: bool,
    ) -> Result<HashSet<&'a str>> {
        let mut vars = vec![];
        for &s in items {
            variables(s, &mut vars)?;
            if let Some(f) = item(s).filter(|d| d.js_kind() == "FunctionDeclaration") {
                vars.push(function_name(f)?);
            }
        }
        vars.extend(self.legacy.publish.values().copied());
        let mut seen = HashSet::new();
        for name in vars {
            if !seen.insert(name) {
                continue;
            }
            if params.contains(name) {
                if !split {
                    continue;
                }
                self.emit(format!(".read {}", quote(name)));
            } else {
                self.emit(UNDEFINED);
            }
            self.reserve(name, true);
            self.emit(format!(".init {}", quote(name)));
        }
        Ok(seen)
    }

    pub(super) fn predeclare(&mut self, items: &[Node<'a>], body: bool) -> Result<()> {
        self.reserve_declarations(items, body)?;
        self.hoist_functions(items, body)
    }

    fn reserve_declarations(&mut self, items: &[Node<'a>], body: bool) -> Result<()> {
        for &s in items {
            let Some(n) = item(s) else { continue };
            match n.js_kind() {
                "VariableDeclaration" if n.declaration_kind() != "var" => self.lexical(n)?,
                "ClassDeclaration" => self.lexical(n)?,
                "FunctionDeclaration" if !body => self.lexical(n)?,
                "FunctionDeclaration" => {}
                _ if s.js_kind() == "ExportDefaultDeclaration" => self.reserve("*default*", false),
                _ => {}
            }
        }
        Ok(())
    }

    fn hoist_functions(&mut self, items: &[Node<'a>], body: bool) -> Result<()> {
        let mut seen = HashSet::new();
        for n in items.iter().rev().copied().filter_map(item) {
            if n.js_kind() != "FunctionDeclaration" {
                continue;
            }
            let name = function_name(n)?;
            if !seen.insert(name) {
                continue;
            }
            self.function(n, "default", "ordinary")?;
            let op = if !body {
                ".init"
            } else if self.eval_body && !self.strict {
                ".evalWrite"
            } else {
                ".write"
            };
            self.emit(format!("{op} {}", quote(name)));
        }
        Ok(())
    }

    pub(super) fn linked_json(&mut self) -> (usize, usize) {
        self.reserve("*default*", false);
        self.emit(".moduleEnd");
        let hoist = self.ops.len();
        self.emit(".moduleEnd");
        let evaluate = self.ops.len();
        self.emit(format!(".jsonModule {}", self.file));
        self.emit(".init \"*default*\"");
        self.emit(UNDEFINED);
        self.emit(".ret");
        (hoist, evaluate)
    }

    pub(super) fn evaluation(&mut self, root: Node<'a>) -> Result<()> {
        self.completion = true;
        self.eval_body = true;
        let items = root.list("body");
        if self.strict {
            self.vars(&items, &HashSet::new(), false)?;
        } else {
            self.legacy = super::legacy::Legacy::collect(&items, &[])?;
            let mut functions = vec![];
            let mut vars = vec![];
            let mut seen = HashSet::new();
            for n in items.iter().rev().copied().map(unlabel) {
                if n.js_kind() == "FunctionDeclaration" {
                    let name = function_name(n)?;
                    if seen.insert(name) {
                        functions.push(name);
                    }
                }
            }
            functions.reverse();
            for &n in &items {
                variables(n, &mut vars)?;
            }
            vars.retain(|name| seen.insert(*name));
            let legacy = self
                .legacy
                .publish
                .values()
                .copied()
                .filter(|name| seen.insert(*name))
                .collect::<Vec<_>>();
            if !seen.is_empty() {
                self.emit(format!(
                    ".evalVars {} {} {}",
                    strings(&functions),
                    strings(&vars),
                    strings(&legacy)
                ));
            }
        }
        self.predeclare(&items, true)?;
        for s in items {
            self.statement(s)?;
        }
        self.emit(".evalEnd");
        Ok(())
    }

    pub(super) fn linked_body(&mut self, root: Node<'a>) -> Result<(usize, usize)> {
        self.allow_await = true;
        let items = root.list("body");
        self.vars(&items, &HashSet::new(), false)?;
        self.reserve_declarations(&items, true)?;
        self.emit(".moduleEnd");
        let hoist = self.ops.len();
        self.hoist_functions(&items, true)?;
        self.emit(".moduleEnd");
        let evaluate = self.ops.len();
        for s in items {
            if !matches!(s.js_kind(), "ImportDeclaration" | "ExportAllDeclaration") {
                self.statement(s)?;
            }
        }
        // Imported modules can finish after the entry has established
        // its export scope. Evaluation writes the existing live cells.
        self.emit(UNDEFINED);
        self.emit(".ret");
        Ok((hoist, evaluate))
    }

    pub(super) fn body(&mut self, job: &Job<'a>) -> Result<()> {
        self.allow_await = job.form == "module" || job.node.asynchronous();
        self.async_generator = job.form == "asyncGenerator";
        match job.node.js_kind() {
            "ClassExpression" | "ClassDeclaration" => {
                self.emit(if job.form == "derivedClass" {
                    ".superDefault"
                } else {
                    UNDEFINED
                });
                self.emit(".ret");
                return Ok(());
            }
            "PropertyDefinition" => {
                self.field_value(job.node.get("value"))?;
                self.emit(".ret");
                return Ok(());
            }
            _ => {}
        }
        let module = job.form == "module";
        let static_block = job.node.js_kind() == "StaticBlock";
        let mut params = HashSet::new();
        let body = if module || static_block {
            job.node
        } else {
            params = self.parameters(job)?;
            job.node.get("body")
        };
        if !module && !static_block && body.js_kind() != "BlockStatement" {
            if !self.strict && uses_eval(body) {
                self.emit(format!(".evalScope {} []", ordered(&params)));
            }
            self.expression(body)?;
            self.emit(".ret");
            return Ok(());
        }
        let items = body.list("body");
        if !self.strict {
            self.legacy = super::legacy::Legacy::collect(&items, &job.node.list("params"))?;
        }
        if module && self.script {
            self.globals(&items)?;
        } else {
            let split = job.node.list("params").into_iter().any(parameter_effects);
            let mut vars = self.vars(&items, &params, split)?;
            if !self.strict && items.iter().copied().any(uses_eval) {
                if !split {
                    vars.extend(params);
                }
                self.emit(format!(".evalScope {} []", ordered(&vars)));
            } else if !self.legacy.publish.is_empty() {
                self.emit(".saveVars");
            }
        }
        self.predeclare(&items, true)?;
        if module && self.script && job.node.has("fragments") {
            self.emit(".scriptScope");
        }
        if job.form == "generator" {
            self.emit(".startGenerator");
        } else if self.async_generator {
            self.emit(".startAsyncGenerator");
        }
        for s in items {
            self.statement(s)?;
        }
        if module {
            self.emit(".moduleEnd");
        } else {
            self.emit(UNDEFINED);
            self.emit(".ret");
        }
        Ok(())
    }

    pub(super) fn declaration(&mut self, n: Node<'a>) -> Result<()> {
        let lexical = n.declaration_kind() != "var";
        for d in n.list("declarations") {
            let target = d.get("id");
            if !lexical && self.script && target.js_kind() == "Identifier" {
                if let Some(value) = d.child("init") {
                    let name = target.identifier()?;
                    self.emit(format!(".resolveName {}", quote(name)));
                    self.named(value, name)?;
                    self.emit(format!(".storeName {}", quote(name)));
                    self.emit(".pop");
                }
                continue;
            }
            if let Some(value) = d.child("init") {
                self.named(value, target.text())?;
            } else if lexical {
                self.emit(UNDEFINED);
            } else {
                continue;
            }
            self.pattern(target, lexical)?;
        }
        Ok(())
    }
}
