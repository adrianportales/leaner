//! Lower a closed, strict module to the resumable Lean local machine.
//! Only parser-validated identifiers and canonical numeric digits reach the
//! printer. Effectful expressions are sequenced before their residual terms.
mod aggregate;
mod certificate;
mod expressions;
mod functions;
pub(crate) mod heap;
pub(crate) mod link;
mod modules;
mod optional;
mod program;
mod regexp;
mod strings;
mod switch;

use crate::ast::Node;
use crate::{Rejection, Result};
pub(crate) use certificate::mapped_unary;
pub use link::{
    JavaScriptBundle, JavaScriptModule, ModuleRequest, compile_javascript_heap_modules,
    compile_javascript_modules,
};
use program::Program;
use sha2::{Digest, Sha256};
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};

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

/// Instantiate the closed module before entering any function.
pub(super) fn emit<'a>(
    root: Node<'a>,
    source: &str,
    namespace: &str,
    certify: bool,
) -> Result<String> {
    let modules::Module {
        functions: funcs,
        constants,
        exports,
        values,
        internal,
        ..
    } = modules::Module::read(root, false, true)?;
    let globals = funcs
        .iter()
        .filter_map(|f| {
            f.binding
                .map(|name| (name, Callable::new(name.to_owned(), f.node)))
        })
        .collect();
    let certificate = if certify {
        let witness = match exports.as_slice() {
            [(name, index)] if !internal && values.is_empty() && funcs.len() == 1 => {
                certificate::propose(source, name, funcs[*index].node)
            }
            [(name, index)]
                if !internal && values.is_empty() && funcs.len() == 2 && constants.is_empty() =>
            {
                certificate::compose(source, name, funcs[*index].node, funcs[1 - index].node)
            }
            _ => None,
        };
        Some(witness.ok_or_else(|| {
            root.reject(
                "JS_CERTIFICATE",
                "The exact module bytes are outside the certified JavaScript grammars.",
            )
        })?)
    } else {
        None
    };
    let mut program = Program::default();
    for f in &funcs {
        program.lower(f.node, f.binding.map(str::to_owned), &globals, &constants)?;
    }
    let identity = format!("-- ECMAScript module SHA-256: {:x}", Sha256::digest(source));
    Ok(program.render(
        namespace,
        &identity,
        &exports,
        &values,
        internal,
        certificate,
    ))
}

#[derive(Clone)]
struct Callable {
    key: String,
    actuals: bool,
}

impl Callable {
    fn new(key: String, function: Node) -> Self {
        Self {
            key,
            actuals: functions::needs_actuals(function),
        }
    }
}

#[derive(Clone)]
struct Scope<'a> {
    globals: &'a HashMap<&'a str, Callable>,
    constants: &'a HashMap<&'a str, String>,
    locals: Vec<&'a str>,
    aggregates: HashMap<usize, aggregate::Aggregate<'a>>,
    numeric: HashSet<usize>,
    unsafe_writes: HashSet<&'a str>,
    resized: HashSet<&'a str>,
    callback_result: Option<String>,
    fresh: Cell<usize>,
    called: &'a RefCell<HashSet<String>>,
}

impl<'a> Scope<'a> {
    fn hoist(&mut self, s: Node<'a>, bindings: &mut Vec<String>) -> Result<()> {
        match s.kind() {
            "VariableDeclaration" if s.declaration_kind() == "var" => {
                for d in s.list("declarations") {
                    for name in aggregate::bound_names(d.get("id"))? {
                        if !self.locals.contains(&name) {
                            self.locals.push(name);
                            bindings.push(format!("(.declare \"{name}\" true {UNDEFINED})"));
                        }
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
            "ForOfStatement" | "ForInStatement" => {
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
            "ForOfStatement" | "ForInStatement" => return self.for_of(s, &labels),
            _ => {}
        }
        let mut steps = Vec::new();
        let stmt = match s.kind() {
            "EmptyStatement" | "Directive" => ".skip".into(),
            "BlockStatement" => format!("(.block {})", self.block(s)?),
            "VariableDeclaration" => {
                let mut parts = Vec::new();
                for d in s.list("declarations") {
                    if d.get("id").kind() != "Identifier" {
                        self.pattern(d, s.declaration_kind(), false, &mut parts)?;
                        continue;
                    }
                    let name = d.get("id").identifier()?;
                    match s.declaration_kind() {
                        "var" => {
                            if let Some(init) = d.child("init") {
                                if self.aggregate(name).is_some() {
                                    return Err(unsupported(d));
                                }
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
            "ReturnStatement" => {
                let value = s
                    .child("argument")
                    .map(|e| self.expr(e, &mut steps))
                    .transpose()?
                    .unwrap_or_else(|| UNDEFINED.into());
                if let Some(slot) = &self.callback_result {
                    format!("(.seq (.assign \"{slot}\" {value}) (.breakTo \"{slot}\"))")
                } else {
                    format!("(.ret {value})")
                }
            }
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
        if self.array_effect(e, &mut steps)? {
            return Ok(sequence(&steps));
        }
        let value = self.expr(e, &mut steps)?;
        steps.push(format!("(.evaluate {value})"));
        Ok(sequence(&steps))
    }
}
