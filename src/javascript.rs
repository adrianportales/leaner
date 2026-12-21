//! Lower a closed, strict module to the resumable Lean local machine.
//! Only parser-validated identifiers and canonical numeric digits reach the
//! printer. No expression can call user code or write an enclosing binding.
mod certificate;

use crate::ast::Node;
use crate::names::safe_name;
use crate::{Rejection, Result};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fmt::Write;

const UNDEFINED: &str = "(.lit .undefined)";
const TRUE: &str = "(.lit (.bool true))";

fn unsupported(node: Node) -> Rejection {
    node.reject(
        "JS_UNSUPPORTED",
        format!("Unsupported ECMAScript construct: {}.", node.kind()),
    )
}

// Balance statement lists to avoid a term depth proportional to the file length.
// Both declaration collection and execution visit the two halves in order.
fn sequence(parts: &[String]) -> String {
    match parts {
        [] => ".skip".into(),
        [only] => only.clone(),
        _ => {
            let (a, b) = parts.split_at(parts.len() / 2);
            format!("(.seq {}\n    {})", sequence(a), sequence(b))
        }
    }
}

pub(super) fn emit(root: Node, source: &str, namespace: &str, certify: bool) -> Result<String> {
    let mut exports = Vec::new();
    let mut globals = HashSet::new();
    for item in root.list("body") {
        let default = match item.kind() {
            "EmptyStatement" | "Directive" => continue,
            "ExportNamedDeclaration" => false,
            "ExportDefaultDeclaration" => true,
            _ => return Err(unsupported(item)),
        };
        let decl = item.child("declaration").ok_or_else(|| unsupported(item))?;
        match decl.kind() {
            "FunctionDeclaration" | "ArrowFunctionExpression" | "FunctionExpression" => {
                let name = decl.child("id").map(|id| id.text());
                globals.extend(name);
                exports.push((
                    if default {
                        "default"
                    } else {
                        name.ok_or_else(|| unsupported(decl))?
                    },
                    decl,
                ));
            }
            "VariableDeclaration" if decl.declaration_kind() == "const" => {
                for d in decl.list("declarations") {
                    let name = d.get("id").identifier()?;
                    let f = d.child("init").ok_or_else(|| unsupported(d))?;
                    if !matches!(f.kind(), "ArrowFunctionExpression" | "FunctionExpression")
                        || f.has("id")
                    {
                        return Err(unsupported(f));
                    }
                    globals.insert(name);
                    exports.push((name, f));
                }
            }
            _ => return Err(unsupported(decl)),
        }
    }
    if exports.is_empty() {
        return Err(root.reject("JS_EXPORT", "Expected at least one exported function."));
    }

    let certificate = if certify {
        let (name, f) = exports[0];
        Some(certificate::propose(source, name, f).ok_or_else(|| {
            root.reject(
                "JS_CERTIFICATE",
                "The exact module bytes are outside the certified Boolean and BigInt grammars.",
            )
        })?)
    } else {
        None
    };
    let module = certificate
        .as_ref()
        .map_or_else(|| "Local".to_owned(), |c| format!("Local.{}", c.module));
    let mut out = format!(
        "import Leaner.Source.{module}\n\n-- ECMAScript module SHA-256: {:x}\nnamespace {namespace}\n",
        Sha256::digest(source)
    );
    for (name, f) in exports {
        let mut scope = Scope {
            globals: &globals,
            locals: Vec::new(),
        };
        let body = scope.function(f)?;
        let args = if f.list("params").is_empty() {
            "_args"
        } else {
            "args"
        };
        writeln!(out, "\ndef «{}» ({args} : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=\n  {body}", safe_name(name)).unwrap();
    }
    if let Some(c) = certificate {
        out.push_str(&c.theorem);
    }
    writeln!(out, "\nend {namespace}").unwrap();
    Ok(out)
}

struct Scope<'a> {
    globals: &'a HashSet<&'a str>,
    locals: Vec<&'a str>,
}

impl<'a> Scope<'a> {
    fn function(&mut self, f: Node<'a>) -> Result<String> {
        let mut bindings = Vec::new();
        for (i, p) in f.list("params").into_iter().enumerate() {
            let name = p.identifier()?;
            self.locals.push(name);
            bindings.push(format!(
                "(.declare \"{name}\" true (.lit (args[{i}]?.getD .undefined)))"
            ));
        }
        let b = f.get("body");
        let body = if b.kind() == "BlockStatement" {
            self.hoist(b, &mut bindings)?;
            self.block(b)?
        } else {
            format!("(.ret {})", self.expr(b)?)
        };
        if bindings.is_empty() {
            return Ok(body);
        }
        // Parameters share a scope with function-scoped var declarations.
        // The strict parser has already rejected conflicting lexical names.
        let mut result = body;
        for binding in bindings.into_iter().rev() {
            result = format!("(.seq {binding}\n    {result})");
        }
        Ok(result)
    }

    fn hoist(&mut self, s: Node<'a>, bindings: &mut Vec<String>) -> Result<()> {
        match s.kind() {
            "VariableDeclaration" if s.declaration_kind() == "var" => {
                for d in s.list("declarations") {
                    let name = d.get("id").identifier()?;
                    if !self.locals.contains(&name) {
                        self.locals.push(name);
                        bindings.push(format!("(.declare \"{name}\" true {UNDEFINED})"));
                    }
                }
            }
            "BlockStatement" => {
                for child in s.list("body") {
                    self.hoist(child, bindings)?;
                }
            }
            "TryStatement" => {
                self.hoist(s.get("block"), bindings)?;
                if let Some(catch) = s.child("handler") {
                    self.hoist(catch.get("body"), bindings)?;
                }
                if let Some(cleanup) = s.child("finalizer") {
                    self.hoist(cleanup, bindings)?;
                }
            }
            "IfStatement" => {
                self.hoist(s.get("consequent"), bindings)?;
                if let Some(other) = s.child("alternate") {
                    self.hoist(other, bindings)?;
                }
            }
            "ForStatement" | "WhileStatement" | "DoWhileStatement" => {
                if let Some(init) = s.child("init") {
                    self.hoist(init, bindings)?;
                }
                self.hoist(s.get("body"), bindings)?;
            }
            _ => {}
        }
        Ok(())
    }

    fn block(&mut self, b: Node<'a>) -> Result<String> {
        let base = self.locals.len();
        let items = b.list("body");
        // Include later declarations so a read before initialization sees
        // the temporal dead zone even if it shadows a global constant.
        for s in &items {
            if s.kind() == "VariableDeclaration" && s.declaration_kind() != "var" {
                for d in s.list("declarations") {
                    self.locals.push(d.get("id").identifier()?);
                }
            }
        }
        let statements = items
            .into_iter()
            .map(|s| self.stmt(s))
            .collect::<Result<Vec<_>>>()?;
        self.locals.truncate(base);
        Ok(sequence(&statements))
    }

    fn branch(&mut self, b: Node<'a>) -> Result<String> {
        if b.kind() == "BlockStatement" {
            self.block(b)
        } else {
            self.stmt(b)
        }
    }

    fn stmt(&mut self, s: Node<'a>) -> Result<String> {
        Ok(match s.kind() {
            "EmptyStatement" | "Directive" => ".skip".into(),
            "BlockStatement" => format!("(.block {})", self.block(s)?),
            "VariableDeclaration" => {
                let mut parts = Vec::new();
                for d in s.list("declarations") {
                    let name = d.get("id").identifier()?;
                    let init = d.child("init").map(|e| self.expr(e)).transpose()?;
                    match s.declaration_kind() {
                        "var" => {
                            if let Some(e) = init {
                                parts.push(format!("(.assign \"{name}\" {e})"));
                            }
                        }
                        "let" | "const" => parts.push(format!(
                            "(.declare \"{name}\" {} {})",
                            s.declaration_kind() == "let",
                            init.as_deref().unwrap_or(UNDEFINED)
                        )),
                        _ => return Err(unsupported(s)),
                    }
                }
                sequence(&parts)
            }
            "ExpressionStatement" => self.effect(s.get("expression"))?,
            "ReturnStatement" => format!(
                "(.ret {})",
                s.child("argument")
                    .map(|e| self.expr(e))
                    .transpose()?
                    .as_deref()
                    .unwrap_or(UNDEFINED)
            ),
            "IfStatement" => format!(
                "(.branch {} {} {})",
                self.expr(s.get("test"))?,
                self.branch(s.get("consequent"))?,
                s.child("alternate")
                    .map(|b| self.branch(b))
                    .transpose()?
                    .as_deref()
                    .unwrap_or(".skip")
            ),
            "WhileStatement" => format!(
                "(.whileDo {} {})",
                self.expr(s.get("test"))?,
                self.branch(s.get("body"))?
            ),
            "DoWhileStatement" => format!(
                "(.doWhile {} {})",
                self.branch(s.get("body"))?,
                self.expr(s.get("test"))?
            ),
            "ThrowStatement" => format!("(.throwValue {})", self.expr(s.get("argument"))?),
            "TryStatement" => {
                let mut body = self.block(s.get("block"))?;
                if let Some(catch) = s.child("handler") {
                    if catch.has("param") {
                        return Err(catch.reject(
                            "JS_UNSUPPORTED",
                            "Use a catch clause without a binding. Error objects are not modeled.",
                        ));
                    }
                    body = format!("(.tryCatch {body} {})", self.block(catch.get("body"))?);
                }
                if let Some(cleanup) = s.child("finalizer") {
                    body = format!("(.tryFinally {body} {})", self.block(cleanup)?);
                }
                body
            }
            "ForStatement" => self.for_loop(s)?,
            "ContinueStatement" if !s.has("label") => ".continueLoop".into(),
            "BreakStatement" if !s.has("label") => ".breakLoop".into(),
            _ => return Err(unsupported(s)),
        })
    }

    fn for_loop(&mut self, s: Node<'a>) -> Result<String> {
        // The update has a distinct continuation: continue must reach it, while
        // a break or return bypasses it. No cell identity escapes this fragment.
        let base = self.locals.len();
        let init = match s.child("init") {
            None => ".skip".into(),
            Some(d) if d.kind() == "VariableDeclaration" => {
                if d.declaration_kind() != "var" {
                    for v in d.list("declarations") {
                        self.locals.push(v.get("id").identifier()?);
                    }
                }
                self.stmt(d)?
            }
            Some(e) => self.effect(e)?,
        };
        let guard = self.guard(s)?;
        let body = self.branch(s.get("body"))?;
        let update = s
            .child("update")
            .map(|e| self.effect(e))
            .transpose()?
            .unwrap_or_else(|| ".skip".into());
        self.locals.truncate(base);
        Ok(format!(
            "(.block (.seq {init} (.forLoop {guard} {body} {update})))"
        ))
    }

    fn guard(&self, s: Node) -> Result<String> {
        Ok(s.child("test")
            .map(|e| self.expr(e))
            .transpose()?
            .unwrap_or_else(|| TRUE.into()))
    }

    fn effect(&self, e: Node<'a>) -> Result<String> {
        match e.kind() {
            "AssignmentExpression" if matches!(e.operator(), "&&=" | "||=" | "??=") => {
                let target = e.get("left");
                let name = target.identifier()?;
                if !self.locals.contains(&name) {
                    return Err(unsupported(target));
                }
                let guard = format!("(.read \"{name}\")");
                let assign = format!("(.assign \"{name}\" {})", self.expr(e.get("right"))?);
                Ok(match e.operator() {
                    "&&=" => format!("(.branch {guard} {assign} .skip)"),
                    "||=" => format!("(.branch {guard} .skip {assign})"),
                    _ => format!("(.branch (.bin .eq {guard} (.lit .null)) {assign} .skip)"),
                })
            }
            "AssignmentExpression" | "UpdateExpression" => {
                let (name, value) = self.assignment(e)?;
                Ok(format!("(.assign \"{name}\" {value})"))
            }
            "SequenceExpression" => Ok(sequence(
                &e.list("expressions")
                    .into_iter()
                    .map(|x| self.effect(x))
                    .collect::<Result<Vec<_>>>()?,
            )),
            _ => Ok(format!("(.evaluate {})", self.expr(e)?)),
        }
    }

    fn assignment(&self, e: Node<'a>) -> Result<(&'a str, String)> {
        let target = match e.kind() {
            "AssignmentExpression" => e.get("left"),
            "UpdateExpression" => e.get("argument"),
            _ => return Err(unsupported(e)),
        };
        let name = target.identifier()?;
        if !self.locals.contains(&name) {
            return Err(unsupported(target));
        }
        let read = format!("(.read \"{name}\")");
        let value = match e.operator() {
            "++" => format!("(.unary .inc {read})"),
            "--" => format!("(.unary .dec {read})"),
            "=" => self.expr(e.get("right"))?,
            op => self.binary(e, op.trim_end_matches('='), read, e.get("right"))?,
        };
        Ok((name, value))
    }

    fn intrinsic(&self, name: &str) -> bool {
        !self.locals.contains(&name) && !self.globals.contains(name)
    }

    fn call(&self, e: Node) -> Result<String> {
        let callee = e.get("callee");
        let args = e.list("arguments");
        let op = match callee.kind() {
            "Identifier" if self.intrinsic(callee.text()) => match callee.text() {
                "String" if args.is_empty() => return Ok("(.lit (.string []))".into()),
                "Number" if args.is_empty() => return Ok("(.lit (.number .zero))".into()),
                "String" => "toString",
                "Boolean" => "boolean",
                "Number" => "number",
                "BigInt" => "bigint",
                _ => return Err(unsupported(e)),
            },
            "MemberExpression" => {
                let name = callee.get("object").identifier()?;
                if !self.intrinsic(name) {
                    return Err(unsupported(e));
                }
                match (name, callee.get("property").identifier()?) {
                    ("Number", "isFinite") => "isFinite",
                    ("Number", "isNaN") => "isNaN",
                    ("Number", "isInteger") => "isInteger",
                    ("Number", "isSafeInteger") => "isSafeInteger",
                    ("Object", "is") if args.len() == 2 => {
                        return Ok(format!(
                            "(.sameValue {} {})",
                            self.expr(args[0])?,
                            self.expr(args[1])?
                        ));
                    }
                    _ => return Err(unsupported(e)),
                }
            }
            _ => return Err(unsupported(e)),
        };
        let arg = match args.as_slice() {
            [] => UNDEFINED.into(),
            [a] => self.expr(*a)?,
            _ => return Err(unsupported(e)),
        };
        Ok(format!("(.unary .{op} {arg})"))
    }

    fn template(&self, e: Node) -> Result<String> {
        let chunks = e.list("quasis");
        let mut result = format!("(.lit (.string {:?}))", chunks[0].units());
        for (expr, chunk) in e.list("expressions").into_iter().zip(&chunks[1..]) {
            result = format!(
                "(.bin .add (.bin .add {result} {}) (.lit (.string {:?})))",
                self.expr(expr)?,
                chunk.units()
            );
        }
        Ok(result)
    }

    fn expr(&self, e: Node) -> Result<String> {
        Ok(match e.kind() {
            "Identifier" => {
                let id = e.text();
                if self.locals.contains(&id) {
                    format!("(.read \"{id}\")")
                } else if self.globals.contains(id) {
                    return Err(unsupported(e));
                } else {
                    match id {
                        "undefined" => UNDEFINED.into(),
                        "NaN" => "(.lit (.number .nan))".into(),
                        "Infinity" => "(.lit (.number .posInf))".into(),
                        _ => {
                            return Err(
                                e.reject("JS_FREE", format!("Unbound or external name: {id}."))
                            );
                        }
                    }
                }
            }
            "CallExpression" => self.call(e)?,
            "TemplateLiteral" => self.template(e)?,
            "string" => format!("(.lit (.string {:?}))", e.units()),
            "ComputedMember" if e.has("property") && e.get("property").kind() == "number" => {
                let index = e.get("property").constant().ok_or_else(|| unsupported(e))? as u64;
                format!("(.unary (.index {index}) {})", self.expr(e.get("object"))?)
            }
            "MemberExpression"
                if e.get("property").text() == "length"
                    && e.get("property").kind() == "Identifier" =>
            {
                format!("(.unary .length {})", self.expr(e.get("object"))?)
            }
            "MemberExpression"
                if e.get("object").kind() == "Identifier"
                    && e.get("object").text() == "Number"
                    && self.intrinsic("Number") =>
            {
                let word = match e.get("property").identifier()? {
                    "MAX_VALUE" => "7fefffffffffffff",
                    "MIN_VALUE" => "0000000000000001",
                    "MAX_SAFE_INTEGER" => "433fffffffffffff",
                    "MIN_SAFE_INTEGER" => "c33fffffffffffff",
                    "EPSILON" => "3cb0000000000000",
                    "POSITIVE_INFINITY" => "7ff0000000000000",
                    "NEGATIVE_INFINITY" => "fff0000000000000",
                    "NaN" => "7ff8000000000000",
                    _ => return Err(unsupported(e)),
                };
                format!("(.lit (.number (.ofBits 0x{word})))")
            }
            "null" => "(.lit .null)".into(),
            "boolean" => format!("(.lit (.bool {}))", e.text()),
            "number" => format!("(.lit (.number (.ofBits 0x{})))", e.text()),
            "bigint" => format!("(.lit (.bigint {}))", e.text()),
            "ConditionalExpression" => format!(
                "(.choose {} {} {})",
                self.expr(e.get("test"))?,
                self.expr(e.get("consequent"))?,
                self.expr(e.get("alternate"))?
            ),
            "UnaryExpression" => {
                let op = match e.operator() {
                    "!" => "negated",
                    "+" => "unary .plus",
                    "-" => "unary .minus",
                    "~" => "unary .bitNot",
                    "void" => "unary .voidOp",
                    "typeof" => "unary .typeOf",
                    _ => return Err(unsupported(e)),
                };
                format!("(.{op} {})", self.expr(e.get("argument"))?)
            }
            "BinaryExpression" => {
                self.binary(e, e.operator(), self.expr(e.get("left"))?, e.get("right"))?
            }
            "LogicalExpression" => {
                let op = match e.operator() {
                    "&&" => "andThen",
                    "||" => "orElse",
                    "??" => "coalesce",
                    _ => return Err(unsupported(e)),
                };
                format!(
                    "(.{op} {} {})",
                    self.expr(e.get("left"))?,
                    self.expr(e.get("right"))?
                )
            }
            "SequenceExpression" => {
                let mut xs = e.list("expressions").into_iter();
                let mut val = self.expr(xs.next().unwrap())?;
                for x in xs {
                    val = format!("(.comma {val} {})", self.expr(x)?);
                }
                val
            }
            _ => return Err(unsupported(e)),
        })
    }

    fn binary(&self, e: Node, token: &str, left: String, right: Node) -> Result<String> {
        let op = match token {
            "+" => "add",
            "-" => "sub",
            "*" => "mul",
            "/" => "div",
            "%" => "rem",
            "<" => "lt",
            "<=" => "le",
            ">" => "gt",
            ">=" => "ge",
            "===" | "!==" => "strictEq",
            "==" | "!=" => "eq",
            "&" => "bitAnd",
            "|" => "bitOr",
            "^" => "bitXor",
            "<<" => "shl",
            ">>" => "shr",
            ">>>" => "ushr",
            "**" if right.kind() == "UnaryExpression"
                && right.operator() == "-"
                && right.get("argument").kind() == "bigint" =>
            {
                return Ok(format!(
                    "(.powBigInt {left} (-{}))",
                    right.get("argument").text()
                ));
            }
            "**" if right.kind() == "bigint" => {
                return Ok(format!("(.powBigInt {left} {})", right.text()));
            }
            _ => return Err(unsupported(e)),
        };
        let value = format!("(.bin .{op} {left} {})", self.expr(right)?);
        Ok(if matches!(token, "!=" | "!==") {
            format!("(.negated {value})")
        } else {
            value
        })
    }
}
