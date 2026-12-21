//! Lower a closed, strict module to the resumable Lean local machine.
//! Only parser-validated identifiers and canonical numeric digits reach the
//! printer. Effectful expressions are sequenced before their residual terms.
mod aggregate;
mod certificate;
mod expressions;
mod strings;
mod switch;

use crate::ast::Node;
use crate::names::safe_name;
use crate::{Rejection, Result};
use sha2::{Digest, Sha256};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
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

// A labelled continue targets the actual loop, inside synthetic scopes for
// initialization or effectful guards. Keep chained aliases adjacent.
fn labelled(labels: &[&str], mut body: String) -> String {
    for name in labels.iter().rev() {
        body = format!("(.label \"{name}\" {body})");
    }
    body
}

struct Function<'a> {
    binding: Option<&'a str>,
    node: Node<'a>,
}

/// The module is instantiated before any call. All initializers must be
/// function values. A local export alias never introduces a second binding.
pub(super) fn emit<'a>(
    root: Node<'a>,
    source: &str,
    namespace: &str,
    certify: bool,
) -> Result<String> {
    let mut funcs = Vec::new();
    let mut exports = Vec::new();
    let mut aliases = Vec::new();
    let mut globals = HashSet::new();
    for item in root.list("body") {
        let (decl, exported, default) = match item.kind() {
            "EmptyStatement" | "Directive" => continue,
            "ExportNamedDeclaration" if item.has("source") => return Err(unsupported(item)),
            "ExportNamedDeclaration" if !item.has("declaration") => {
                for spec in item.list("specifiers") {
                    aliases.push((
                        spec.get("exported").identifier()?,
                        spec.get("local").identifier()?,
                    ));
                }
                continue;
            }
            "ExportNamedDeclaration" => (item.get("declaration"), true, false),
            "ExportDefaultDeclaration" => (item.get("declaration"), true, true),
            _ => (item, false, false),
        };
        let mut register = |binding: Option<&'a str>, node| {
            let index = funcs.len();
            if exported {
                let name = if default {
                    "default"
                } else {
                    binding.expect("named declaration")
                };
                exports.push((name, index));
            }
            globals.extend(binding);
            funcs.push(Function { binding, node });
        };
        match decl.kind() {
            "FunctionDeclaration" | "ArrowFunctionExpression" | "FunctionExpression" => {
                if decl.kind() == "FunctionExpression" && decl.has("id") {
                    return Err(unsupported(decl));
                }
                register(decl.child("id").map(|id| id.text()), decl);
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
                    register(Some(name), f);
                }
            }
            _ => return Err(unsupported(decl)),
        }
    }
    for (name, local) in aliases {
        let index = funcs
            .iter()
            .position(|f| f.binding == Some(local))
            .ok_or_else(|| unsupported(root))?;
        exports.push((name, index));
    }
    if exports.is_empty() {
        return Err(root.reject("JS_EXPORT", "Expected at least one exported function."));
    }
    let certificate = if certify {
        let (name, index) = exports[0];
        let f = funcs[index].node;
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
    let called = RefCell::new(HashSet::new());
    let mut bodies = Vec::new();
    for f in &funcs {
        let mut scope = Scope {
            globals: &globals,
            locals: Vec::new(),
            aggregates: HashMap::new(),
            numeric: HashSet::new(),
            unsafe_writes: HashSet::new(),
            fresh: Cell::new(0),
            called: &called,
        };
        bodies.push(scope.function(f.node)?);
    }
    // Store each callee once, even for mutual recursion. The machine keeps
    // the module table on the continuation stack, outside all local scopes.
    let called = called.into_inner();
    if !called.is_empty() {
        writeln!(out,"\nprivate def ts_moduleFunctions (entry : _root_.Leaner.Source.Local.Stmt) : _root_.Leaner.Source.Local.Stmt :=").unwrap();
        for (i, f) in funcs.iter().enumerate() {
            if let Some(name) = f.binding.filter(|n| called.contains(*n)) {
                let params = f
                    .node
                    .list("params")
                    .iter()
                    .map(|p| format!("\"{}\"", p.text()))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    out,
                    "  (.withFunction \"{name}\" [{params}] {}",
                    bodies[i].1
                )
                .unwrap();
            }
        }
        writeln!(out, "  entry{}", ")".repeat(called.len())).unwrap();
    }
    for (name, i) in exports {
        let body = &bodies[i].0;
        let args = if funcs[i].node.list("params").is_empty() {
            "_args"
        } else {
            "args"
        };
        let wrap = if called.is_empty() {
            ""
        } else {
            "ts_moduleFunctions "
        };
        writeln!(out, "\ndef «{}» ({args} : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=\n  {wrap}{body}", safe_name(name)).unwrap();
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
    aggregates: HashMap<usize, aggregate::Aggregate<'a>>,
    numeric: HashSet<usize>,
    unsafe_writes: HashSet<&'a str>,
    fresh: Cell<usize>,
    called: &'a RefCell<HashSet<String>>,
}

impl<'a> Scope<'a> {
    fn function(&mut self, f: Node<'a>) -> Result<(String, String)> {
        self.record_writes(f);
        let mut bindings = Vec::new();
        for (i, p) in f.list("params").into_iter().enumerate() {
            let name = p.identifier()?;
            self.locals.push(name);
            bindings.push(format!(
                "(.declare \"{name}\" true (.lit (args[{i}]?.getD .undefined)))"
            ));
        }
        let params = bindings.len();
        let b = f.get("body");
        let body = if b.kind() == "BlockStatement" {
            self.hoist(b, &mut bindings)?;
            self.block(b)?
        } else {
            let mut steps = Vec::new();
            let result = self.expr(b, &mut steps)?;
            steps.push(format!("(.ret {result})"));
            sequence(&steps)
        };
        // Caller-supplied environments already contain the parameters.
        let mut callee = body;
        for binding in bindings.drain(params..).rev() {
            callee = format!("(.seq {binding}\n    {callee})");
        }
        let mut entry = callee.clone();
        for binding in bindings.into_iter().rev() {
            entry = format!("(.seq {binding}\n    {entry})");
        }
        Ok((entry, callee))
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
            "SwitchStatement" => {
                for case in s.list("cases") {
                    for item in case.list("consequent") {
                        self.hoist(item, bindings)?;
                    }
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
            "LabeledStatement" => self.hoist(s.get("body"), bindings)?,
            "ForOfStatement" => {
                self.hoist(s.get("left"), bindings)?;
                self.hoist(s.get("body"), bindings)?;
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
                    self.bind_lexical(d)?;
                }
            }
        }
        let statements = items
            .into_iter()
            .map(|s| self.stmt(s))
            .collect::<Result<Vec<_>>>()?;
        self.truncate(base);
        Ok(sequence(&statements))
    }

    fn branch(&mut self, b: Node<'a>) -> Result<String> {
        if b.kind() == "BlockStatement" {
            self.block(b)
        } else {
            self.stmt(b)
        }
    }

    fn stmt(&mut self, mut s: Node<'a>) -> Result<String> {
        let mut labels = Vec::new();
        while s.kind() == "LabeledStatement" {
            labels.push(s.get("label").identifier()?);
            s = s.get("body");
        }
        match s.kind() {
            "WhileStatement" | "DoWhileStatement" => {
                return self.loop_body(s, ".skip".into(), &labels);
            }
            "ForStatement" => return self.for_loop(s, &labels),
            "ForOfStatement" => return self.for_of(s, &labels),
            _ => {}
        }
        let mut steps = Vec::new();
        let stmt = match s.kind() {
            "EmptyStatement" | "Directive" => ".skip".into(),
            "BlockStatement" => format!("(.block {})", self.block(s)?),
            "VariableDeclaration" => {
                let mut parts = Vec::new();
                for d in s.list("declarations") {
                    let name = d.get("id").identifier()?;
                    match s.declaration_kind() {
                        "var" => {
                            if let Some(init) = d.child("init") {
                                let e = self.expr(init, &mut parts)?;
                                parts.push(format!("(.assign \"{name}\" {e})"));
                            }
                        }
                        "let" | "const" => {
                            let init = self.init_lexical(d, &mut parts, false)?;
                            parts.push(format!(
                                "(.declare \"{name}\" {} {init})",
                                s.declaration_kind() == "let",
                            ));
                        }
                        _ => return Err(unsupported(s)),
                    }
                }
                sequence(&parts)
            }
            "ExpressionStatement" => self.effect(s.get("expression"))?,
            "ReturnStatement" => format!(
                "(.ret {})",
                s.child("argument")
                    .map(|e| self.expr(e, &mut steps))
                    .transpose()?
                    .as_deref()
                    .unwrap_or(UNDEFINED)
            ),
            "IfStatement" => format!(
                "(.branch {} {} {})",
                self.expr(s.get("test"), &mut steps)?,
                self.branch(s.get("consequent"))?,
                s.child("alternate")
                    .map(|b| self.branch(b))
                    .transpose()?
                    .as_deref()
                    .unwrap_or(".skip")
            ),
            "ThrowStatement" => format!(
                "(.throwValue {})",
                self.expr(s.get("argument"), &mut steps)?
            ),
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
            "SwitchStatement" => self.switch(s)?,
            "ContinueStatement" | "BreakStatement" => {
                let op = if s.kind() == "ContinueStatement" {
                    "continue"
                } else {
                    "break"
                };
                if let Some(label) = s.child("label") {
                    format!("(.{op}To \"{}\")", label.identifier()?)
                } else {
                    format!(".{op}Loop")
                }
            }
            _ => return Err(unsupported(s)),
        };
        steps.push(stmt);
        Ok(labelled(&labels, sequence(&steps)))
    }

    fn for_loop(&mut self, s: Node<'a>, labels: &[&str]) -> Result<String> {
        // The update has a distinct continuation: continue must reach it, while
        // a break or return bypasses it. No cell identity escapes this fragment.
        let base = self.locals.len();
        let init = match s.child("init") {
            None => ".skip".into(),
            Some(d) if d.kind() == "VariableDeclaration" => {
                if d.declaration_kind() != "var" {
                    for v in d.list("declarations") {
                        self.bind_lexical(v)?;
                    }
                }
                self.stmt(d)?
            }
            Some(e) => self.effect(e)?,
        };
        let update = s
            .child("update")
            .map(|e| self.effect(e))
            .transpose()?
            .unwrap_or_else(|| ".skip".into());
        let body = self.loop_body(s, update, labels)?;
        self.truncate(base);
        Ok(format!("(.block (.seq {init} {body}))"))
    }

    fn loop_body(&mut self, s: Node<'a>, update: String, labels: &[&str]) -> Result<String> {
        let body = self.branch(s.get("body"))?;
        let mut steps = Vec::new();
        let guard = s
            .child("test")
            .map(|e| self.expr(e, &mut steps))
            .transpose()?
            .unwrap_or_else(|| TRUE.into());
        if steps.is_empty() {
            return Ok(labelled(
                labels,
                match s.kind() {
                    "WhileStatement" => format!("(.whileDo {guard} {body})"),
                    "DoWhileStatement" => format!("(.doWhile {body} {guard})"),
                    _ => format!("(.forLoop {guard} {body} {update})"),
                },
            ));
        }
        // Effectful guards must run on every test, including after continue.
        if s.kind() == "DoWhileStatement" {
            let flag = self.temp();
            steps.push(format!("(.assign \"{flag}\" {guard})"));
            let inner = labelled(
                labels,
                format!("(.forLoop (.read \"{flag}\") {body} {})", sequence(&steps)),
            );
            Ok(format!(
                "(.block (.seq (.declare \"{flag}\" true {TRUE}) {inner}))"
            ))
        } else {
            steps.push(format!("(.branch {guard} {body} .breakLoop)"));
            Ok(labelled(
                labels,
                format!("(.forLoop {TRUE} {} {update})", sequence(&steps)),
            ))
        }
    }

    fn effect(&self, e: Node) -> Result<String> {
        let mut steps = Vec::new();
        let value = self.expr(e, &mut steps)?;
        steps.push(format!("(.evaluate {value})"));
        Ok(sequence(&steps))
    }
}
