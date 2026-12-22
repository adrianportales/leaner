use super::{Builder, Label, Node, Result, UNDEFINED, modules, quote, unsupported};

#[derive(Clone, Copy, PartialEq)]
enum Use {
    Value,
    Method,
    Delete,
}

#[derive(Clone, Copy)]
struct Chain {
    end: Label,
    usage: Use,
}

fn binary(n: Node, token: &str) -> Result<&'static str> {
    Ok(match token {
        "+" => ".binary .add",
        "-" => ".binary .sub",
        "*" => ".binary .mul",
        "/" => ".binary .div",
        "%" => ".binary .rem",
        "**" => ".binary .power",
        "<" => ".binary .lt",
        "<=" => ".binary .le",
        ">" => ".binary .gt",
        ">=" => ".binary .ge",
        "===" | "!==" => ".binary .strictEq",
        "==" | "!=" => ".binary .eq",
        "&" => ".binary .bitAnd",
        "|" => ".binary .bitOr",
        "^" => ".binary .bitXor",
        "<<" => ".binary .shl",
        ">>" => ".binary .shr",
        ">>>" => ".binary .ushr",
        "in" => ".inOp",
        "instanceof" => ".instanceOf",
        _ => return Err(unsupported(n)),
    })
}

fn short(token: &str) -> Option<&'static str> {
    match token {
        "&&" => Some(".branch .falsy"),
        "||" => Some(".branch .truthy"),
        "??" => Some(".branch .present"),
        _ => None,
    }
}

impl<'a> Builder<'a, '_> {
    fn string(&mut self, units: &[u16]) {
        self.emit(format!(".lit (.string {units:?})"));
    }

    fn text(&mut self, text: &str) {
        self.string(&text.encode_utf16().collect::<Vec<_>>());
    }

    pub(super) fn property_name(&mut self, p: Node<'a>) -> Result<()> {
        let key = p.get("key");
        if p.computed() {
            self.expression(key)?;
            self.emit(".key");
        } else if key.js_kind() == "Identifier" {
            self.text(key.identifier()?);
        } else if key.js_kind() == "PrivateIdentifier" {
            self.expression(key)?;
        } else {
            self.emit(format!(".lit {}", modules::literal(key)?));
            self.emit(".key");
        }
        Ok(())
    }

    fn object(&mut self, e: Node<'a>) -> Result<()> {
        self.emit(".object");
        for p in e.list("properties") {
            if p.js_kind() == "SpreadElement" {
                self.expression(p.get("argument"))?;
                self.emit(".copyData");
                continue;
            }
            if p.js_kind() != "Property" {
                return Err(unsupported(p));
            }
            self.property_name(p)?;
            let v = p.get("value");
            let key = p.get("key");
            let mode = match p.declaration_kind() {
                "get" => "getter",
                "set" => "setter",
                "init" if p.method() => "method",
                "init"
                    if !p.shorthand()
                        && !p.computed()
                        && (key.text() == "__proto__"
                            || key.units().iter().copied().eq("__proto__".encode_utf16())) =>
                {
                    "prototype"
                }
                "init" => "data",
                _ => return Err(unsupported(p)),
            };
            match mode {
                "getter" | "setter" | "method" => self.method(p, mode)?,
                "data" => self.property_value(v)?,
                _ => self.expression(v)?,
            }
            self.emit(format!(".define .{mode} true"));
        }
        Ok(())
    }

    fn elements(&mut self, items: &[Node<'a>]) -> Result<()> {
        self.emit(".array");
        for &item in items {
            match item.js_kind() {
                "Elision" => self.emit(".hole"),
                "SpreadElement" => {
                    self.expression(item.get("argument"))?;
                    self.emit(".spread");
                }
                _ => {
                    self.expression(item)?;
                    self.emit(".append");
                }
            }
        }
        Ok(())
    }

    fn arguments(&mut self, n: Node<'a>, construct: bool) -> Result<()> {
        let args = n.list("arguments");
        let super_call = n.get("callee").js_kind() == "Super";
        let eval = !construct && super::declarations::direct_eval(n);
        if args.iter().any(|n| n.js_kind() == "SpreadElement") {
            self.elements(&args)?;
            self.emit(if eval {
                ".callEval none"
            } else if super_call {
                ".superApply"
            } else if construct {
                ".constructArray"
            } else {
                ".apply"
            });
        } else {
            for &a in &args {
                self.expression(a)?;
            }
            if eval {
                self.emit(format!(".callEval (some {})", args.len()));
                return Ok(());
            }
            let op = if super_call {
                ".superCall"
            } else if construct {
                ".construct"
            } else {
                ".call"
            };
            self.emit(format!("{op} {}", args.len()));
        }
        Ok(())
    }

    fn member_key(&mut self, n: Node<'a>) -> Result<()> {
        let key = n.get("property");
        if n.computed() || key.js_kind() == "PrivateIdentifier" {
            self.expression(key)?;
        } else if key.js_kind() == "Identifier" {
            self.text(key.identifier()?);
        } else {
            return Err(unsupported(key));
        }
        if n.get("object").js_kind() == "Super" {
            self.emit(".superRef");
        }
        Ok(())
    }

    pub(super) fn reference(&mut self, n: Node<'a>) -> Result<()> {
        self.expression(n.get("object"))?;
        self.member_key(n)
    }

    // Every optional link exits the entire innermost chain, even when
    // non-optional property accesses and calls follow. A parenthesized
    // chain in callee position still keeps its successful receiver.
    fn optional(&mut self, n: Node<'a>, chain: Option<Chain>, method: bool) -> Result<()> {
        if !n.optional() {
            return Ok(());
        }
        let chain = chain.ok_or_else(|| unsupported(n))?;
        let taken = self.label();
        self.emit(if method { ".dup 1" } else { ".dup 0" });
        self.jump(".branch .present", taken);
        self.emit(".pop");
        if method {
            self.emit(".pop");
        }
        self.emit(if chain.usage == Use::Delete {
            ".lit (.bool true)"
        } else {
            UNDEFINED
        });
        if chain.usage == Use::Method {
            self.emit(UNDEFINED);
        }
        self.jump(".jump", chain.end);
        self.mark(taken);
        Ok(())
    }

    fn access(&mut self, n: Node<'a>, chain: Option<Chain>, usage: Use) -> Result<()> {
        match n.js_kind() {
            "Identifier" if self.script && usage != Use::Value => {
                let op = if usage == Use::Delete {
                    ".eraseName"
                } else {
                    ".methodName"
                };
                self.emit(format!("{op} {}", quote(n.identifier()?)));
                return Ok(());
            }
            "ChainExpression" => {
                let end = self.label();
                self.access(n.get("expression"), Some(Chain { end, usage }), usage)?;
                self.mark(end);
                return Ok(());
            }
            "MemberExpression" => {
                self.access(n.get("object"), chain, Use::Value)?;
                self.optional(n, chain, false)?;
                if usage == Use::Method {
                    self.emit(".dup 0");
                }
                self.member_key(n)?;
                self.emit(if usage == Use::Delete {
                    ".erase"
                } else {
                    ".get"
                });
                if usage == Use::Method {
                    self.emit(".swap");
                }
                return Ok(());
            }
            "CallExpression" => {
                if n.get("callee").js_kind() == "Super" {
                    self.emit(".superCtor");
                } else {
                    self.access(n.get("callee"), chain, Use::Method)?;
                }
                self.optional(n, chain, true)?;
                self.arguments(n, false)?;
            }
            _ => self.expression(n)?,
        }
        match usage {
            Use::Method => self.emit(UNDEFINED),
            Use::Delete => {
                self.emit(".pop");
                self.emit(".lit (.bool true)");
            }
            Use::Value => {}
        }
        Ok(())
    }

    fn assignment(&mut self, n: Node<'a>) -> Result<()> {
        let lhs = n.get("left");
        let rhs = n.get("right");
        let op = n
            .operator()
            .strip_suffix('=')
            .ok_or_else(|| unsupported(n))?;
        let member = lhs.js_kind() == "MemberExpression";
        let binding = self.script && lhs.js_kind() == "Identifier";
        if member {
            self.reference(lhs)?;
        } else if binding {
            self.emit(format!(".resolveName {}", quote(lhs.identifier()?)));
        }
        if !op.is_empty() {
            if member {
                self.emit(".getKeep");
            } else if binding {
                self.emit(format!(".loadName {}", quote(lhs.identifier()?)));
            } else {
                self.expression(lhs)?;
            }
        }
        let mut branch = None;
        if let Some(test) = short(op) {
            let stay = self.label();
            self.emit(".dup 0");
            self.jump(test, stay);
            self.emit(".pop");
            branch = Some(stay);
        }
        if op.is_empty() || branch.is_some() {
            self.named(rhs, lhs.text())?;
        } else {
            self.expression(rhs)?;
            self.emit(binary(n, op)?);
        }
        if member {
            self.emit(".put");
        } else if binding {
            self.emit(format!(".storeName {}", quote(lhs.identifier()?)));
        } else {
            self.emit(".dup 0");
            self.pattern(lhs, false)?;
        }
        if let Some(stay) = branch {
            let done = self.label();
            self.jump(".jump", done);
            self.mark(stay);
            if member {
                self.emit(".keep 2");
            } else if binding {
                self.emit(".keep 1");
            }
            self.mark(done);
        }
        Ok(())
    }

    fn update(&mut self, n: Node<'a>) -> Result<()> {
        let lhs = n.get("argument");
        let inc = n.operator() == "++";
        if lhs.js_kind() == "MemberExpression" {
            self.reference(lhs)?;
            self.emit(format!(".update {inc} {}", n.prefix()));
        } else if self.script {
            self.emit(format!(
                ".stepName {} {inc} {}",
                quote(lhs.identifier()?),
                n.prefix()
            ));
        } else {
            self.expression(lhs)?;
            self.emit(".unary .numeric");
            if !n.prefix() {
                self.emit(".dup 0");
            }
            self.emit(if inc { ".unary .inc" } else { ".unary .dec" });
            if n.prefix() {
                self.emit(".dup 0");
            }
            self.emit(format!(".write {}", quote(lhs.identifier()?)));
        }
        Ok(())
    }

    fn unary(&mut self, n: Node<'a>) -> Result<()> {
        let a = n.get("argument");
        if n.operator() == "delete" {
            return self.access(a, None, Use::Delete);
        }
        if n.operator() == "typeof" && a.js_kind() == "Identifier" {
            self.emit(format!(".typeName {}", quote(a.identifier()?)));
            return Ok(());
        }
        self.expression(a)?;
        self.emit(match n.operator() {
            "+" => ".unary .plus",
            "-" => ".unary .minus",
            "~" => ".unary .bitNot",
            "!" => ".logicalNot",
            "typeof" => ".typeOf",
            "void" => ".unary .voidOp",
            _ => return Err(unsupported(n)),
        });
        Ok(())
    }

    pub(super) fn named(&mut self, n: Node<'a>, name: &str) -> Result<()> {
        match n.js_kind() {
            "ArrowFunctionExpression" => self.function(n, name, "arrow"),
            "FunctionExpression" => self.function(n, name, "ordinary"),
            "ClassExpression" => self.class(n, name, false),
            _ => self.expression(n),
        }
    }

    pub(super) fn expression(&mut self, n: Node<'a>) -> Result<()> {
        match n.js_kind() {
            "null" | "boolean" | "number" | "bigint" | "string" => {
                self.emit(format!(".lit {}", modules::literal(n)?))
            }
            "RegExp" => self.emit(format!(
                ".regexp {:?} {:?}",
                n.units(),
                n.text().encode_utf16().collect::<Vec<_>>()
            )),
            "Identifier" => self.emit(format!(".read {}", quote(n.identifier()?))),
            "PrivateIdentifier" => self.emit(format!(".read {}", super::classes::private_name(n))),
            "ThisExpression" | "Super" => self.emit(".read \"*this*\""),
            "MetaProperty" if n.get("meta").text() == "new" => self.emit(".read \"*new.target*\""),
            "MetaProperty" if n.get("meta").text() == "import" => {
                self.emit(format!(".importMeta {}", self.file))
            }
            "ImportExpression" => {
                self.expression(n.get("source"))?;
                if let Some(options) = n.child("options") {
                    self.expression(options)?;
                } else {
                    self.emit(UNDEFINED);
                }
                self.emit(format!(".dynamicImport {}", self.file));
            }
            "ArrowFunctionExpression" | "FunctionExpression" | "ClassExpression" => {
                self.named(n, "")?
            }
            "ArrayExpression" | "SparseArray" => self.elements(&n.list("elements"))?,
            "ObjectExpression" => self.object(n)?,
            "CallExpression" | "MemberExpression" | "ChainExpression" => {
                self.access(n, None, Use::Value)?
            }
            "NewExpression" => {
                self.expression(n.get("callee"))?;
                self.arguments(n, true)?;
            }
            "AssignmentExpression" => self.assignment(n)?,
            "UpdateExpression" => self.update(n)?,
            "UnaryExpression" => self.unary(n)?,
            "BinaryExpression" => {
                self.expression(n.get("left"))?;
                self.expression(n.get("right"))?;
                self.emit(binary(n, n.operator())?);
                if matches!(n.operator(), "!=" | "!==") {
                    self.emit(".logicalNot");
                }
            }
            "LogicalExpression" => {
                let end = self.label();
                self.expression(n.get("left"))?;
                self.emit(".dup 0");
                self.jump(short(n.operator()).ok_or_else(|| unsupported(n))?, end);
                self.emit(".pop");
                self.expression(n.get("right"))?;
                self.mark(end);
            }
            "ConditionalExpression" => {
                let alt = self.label();
                let end = self.label();
                self.expression(n.get("test"))?;
                self.jump(".branch .falsy", alt);
                self.expression(n.get("consequent"))?;
                self.jump(".jump", end);
                self.mark(alt);
                self.expression(n.get("alternate"))?;
                self.mark(end);
            }
            "SequenceExpression" => {
                for (i, x) in n.list("expressions").into_iter().enumerate() {
                    if i > 0 {
                        self.emit(".pop");
                    }
                    self.expression(x)?;
                }
            }
            "AwaitExpression" if self.allow_await => {
                self.uses_await = true;
                self.expression(n.get("argument"))?;
                self.emit(".awaitValue");
                self.emit(".resumeYield");
            }
            "YieldExpression" => {
                if let Some(v) = n.child("argument") {
                    self.expression(v)?;
                } else {
                    self.emit(UNDEFINED);
                }
                if self.async_generator && n.delegate() {
                    self.emit(".asyncDelegate");
                    self.emit(".asyncDelegated");
                } else if self.async_generator {
                    self.emit(".awaitValue");
                    self.emit(".resumeYield");
                    self.emit(".asyncYield");
                    self.emit(".resumeYield");
                } else if n.delegate() {
                    self.emit(".delegateYield");
                } else {
                    self.emit(".yieldValue");
                    self.emit(".resumeYield");
                }
            }
            "TaggedTemplateExpression" => {
                self.access(n.get("tag"), None, Use::Method)?;
                let template = n.get("quasi");
                let parts = template
                    .list("quasis")
                    .iter()
                    .map(|q| {
                        let (cooked, raw) = q.template_part();
                        let value = cooked.map_or_else(|| "none".into(), |u| format!("some {u:?}"));
                        format!("({value}, {raw:?})")
                    })
                    .collect::<Vec<_>>();
                self.emit(format!(".template [{}]", parts.join(", ")));
                let expressions = template.list("expressions");
                for &value in &expressions {
                    self.expression(value)?;
                }
                self.emit(format!(".call {}", 1 + expressions.len()));
            }
            "TemplateLiteral" => {
                let quasis = n.list("quasis");
                self.string(quasis[0].units());
                for (e, q) in n.list("expressions").into_iter().zip(&quasis[1..]) {
                    self.expression(e)?;
                    self.emit(".text");
                    self.emit(".binary .add");
                    self.string(q.units());
                    self.emit(".binary .add");
                }
            }
            _ => return Err(unsupported(n)),
        }
        Ok(())
    }
}
