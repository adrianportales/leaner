//! ECMAScript lowering for Leaner.Source.Heap. Control flow uses
//! absolute instruction indices. Every abrupt transfer also knows how many
//! lexical scopes, iterator records and exception frames it crosses.
mod certificate;
mod classes;
pub(super) mod declarations;
mod dynamic;
mod expressions;
mod legacy;
mod patterns;
mod statements;

use super::{Node, Result, modules, unsupported};
use crate::names::safe_name;
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fmt::Write;

const UNDEFINED: &str = ".lit .undefined";

#[derive(Clone)]
struct Job<'a> {
    node: Node<'a>,
    source: Option<Node<'a>>,
    name: String,
    form: &'static str,
    self_name: Option<&'a str>,
    strict: bool,
}

fn strict_directive(body: Node) -> bool {
    body.list("body")
        .into_iter()
        .take_while(|n| n.js_kind() == "Directive")
        .any(|n| n.text() == "use strict")
}

#[derive(Clone, Copy)]
struct Label(usize);

enum Op {
    Text(String),
    Target(String, Label, String),
}

struct Control<'a> {
    labels: Vec<&'a str>,
    unlabeled: bool,
    exit: (Label, usize),
    step: Option<(Label, usize)>,
}

struct Builder<'a, 'b> {
    jobs: &'b mut Vec<Job<'a>>,
    file: usize,
    source_file: usize,
    script: bool,
    strict: bool,
    completion: bool,
    eval_body: bool,
    allow_await: bool,
    uses_await: bool,
    async_generator: bool,
    legacy: legacy::Legacy<'a>,
    ops: Vec<Op>,
    labels: Vec<Option<usize>>,
    controls: Vec<Control<'a>>,
    depth: usize,
}

fn quote(text: &str) -> String {
    // Only simple identifiers reach a Lean string literal. Foreign export
    // names, control codes, and quotes are emitted as scalar values.
    if text
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"_$.*#".contains(&c))
    {
        format!("\"{text}\"")
    } else {
        let chars = text
            .chars()
            .map(|c| format!("Char.ofNat {}", c as u32))
            .collect::<Vec<_>>();
        format!("(String.mk [{}])", chars.join(", "))
    }
}

// Encode the entire file once. Using UTF-16 spans keeps nested functions
// linear in output size and preserves comments, CRLF and supplementary
// characters in Function.prototype.toString.
fn source_literal(source: &str) -> String {
    let mut out = String::with_capacity(source.len() + 2);
    out.push('"');
    for c in source.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '#' | '\0'..='\x1f' | '\x7f'..='\u{9f}' => write!(out, "\\x{:02x}", c as u32).unwrap(),
            '\u{61c}'
            | '\u{200e}'
            | '\u{200f}'
            | '\u{2028}'..='\u{202e}'
            | '\u{2066}'..='\u{2069}' => write!(out, "\\u{:04x}", c as u32).unwrap(),
            _ => out.push(c),
        }
    }
    out.push('"');
    out
}

fn strings(items: &[&str]) -> String {
    format!(
        "[{}]",
        items
            .iter()
            .map(|s| quote(s))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

pub(super) fn export_name(n: Node) -> Result<String> {
    match n.kind() {
        "Identifier" => Ok(n.identifier()?.into()),
        "string" => String::from_utf16(n.units()).map_err(|_| unsupported(n)),
        _ => Err(unsupported(n)),
    }
}

fn exports(root: Node) -> Result<Vec<(String, String)>> {
    let mut names = vec![];
    let mut internal: Vec<(String, String)> = vec![];
    for s in root.list("body") {
        let s = declarations::unlabel(s);
        match s.js_kind() {
            "ExportNamedDeclaration" if !s.has("source") => {
                if let Some(decl) = s.child("declaration") {
                    for name in declarations::names(decl)? {
                        names.push((name.into(), name.into()));
                    }
                }
                for spec in s.list("specifiers") {
                    names.push((
                        export_name(spec.get("exported"))?,
                        spec.get("local").identifier()?.into(),
                    ));
                }
            }
            "ExportDefaultDeclaration" => {
                let decl = s.get("declaration");
                let name = match decl.js_kind() {
                    "FunctionDeclaration" | "ClassDeclaration" => {
                        declarations::function_name(decl)?
                    }
                    _ => "*default*",
                };
                names.push(("default".into(), name.into()));
            }
            "FunctionDeclaration" => {
                let name = declarations::function_name(s)?;
                internal.push((name.into(), name.into()));
            }
            "ImportDeclaration" | "ExportAllDeclaration" | "ExportNamedDeclaration" => {
                return Err(s.reject(
                    "JS_LINK",
                    "A heap module dependency needs the closed module linker.",
                ));
            }
            _ => {}
        }
    }
    // A source file with no export declarations has verification entry
    // points for its top-level function declarations, as in local mode.
    if names.is_empty()
        && !root
            .list("body")
            .iter()
            .any(|s| s.js_kind().starts_with("Export"))
    {
        let mut seen = HashSet::new();
        internal.retain(|(e, _)| seen.insert(e.clone()));
        Ok(internal)
    } else {
        Ok(names)
    }
}

impl<'a, 'b> Builder<'a, 'b> {
    fn new(jobs: &'b mut Vec<Job<'a>>, file: usize) -> Self {
        Self {
            jobs,
            file,
            source_file: file,
            script: false,
            strict: true,
            completion: false,
            eval_body: false,
            allow_await: false,
            uses_await: false,
            async_generator: false,
            legacy: legacy::Legacy::default(),
            ops: vec![],
            labels: vec![],
            controls: vec![],
            depth: 0,
        }
    }

    fn emit(&mut self, op: impl Into<String>) {
        self.ops.push(Op::Text(op.into()));
    }

    fn label(&mut self) -> Label {
        let l = Label(self.labels.len());
        self.labels.push(None);
        l
    }

    fn mark(&mut self, label: Label) {
        debug_assert!(self.labels[label.0].is_none());
        self.labels[label.0] = Some(self.ops.len());
    }

    fn jump(&mut self, tag: &str, label: Label) {
        self.ops.push(Op::Target(tag.into(), label, String::new()));
    }

    fn escape(&mut self, (target, depth): (Label, usize)) {
        self.ops.push(Op::Target(
            ".escape".into(),
            target,
            format!(" {}", self.depth - depth),
        ));
    }

    fn enter(&mut self) {
        self.emit(".enter");
        self.depth += 1;
    }

    fn leave(&mut self) {
        self.emit(".leave");
        self.depth -= 1;
    }

    fn function(&mut self, node: Node<'a>, inferred: &str, form: &'static str) -> Result<()> {
        self.function_definition(node, inferred, form, node)
    }

    fn method(&mut self, property: Node<'a>, form: &'static str) -> Result<()> {
        self.function_definition(property.get("value"), "", form, property)
    }

    fn function_definition(
        &mut self,
        node: Node<'a>,
        inferred: &str,
        form: &'static str,
        source: Node<'a>,
    ) -> Result<()> {
        let form = match (node.asynchronous(), node.generator(), form) {
            (true, true, _) => "asyncGenerator",
            (false, true, _) => "generator",
            (true, false, "arrow") => "asyncArrow",
            (true, false, _) => "asyncFn",
            _ => form,
        };
        let id = node.child("id").map(Node::identifier).transpose()?;
        let name = id.unwrap_or(inferred).to_owned();
        let self_name = if node.js_kind() == "FunctionExpression" {
            id
        } else {
            None
        };
        let i = self.jobs.len();
        self.jobs.push(Job {
            node,
            source: Some(source),
            name,
            form,
            self_name,
            strict: self.strict || node.child("body").is_some_and(strict_directive),
        });
        self.emit(format!(".closure {i}"));
        Ok(())
    }

    fn finish(self, job: &Job) -> String {
        debug_assert_eq!(self.depth, 0);
        let mut ops = vec![];
        for op in self.ops {
            ops.push(match op {
                Op::Text(text) => text,
                Op::Target(op, label, extra) => {
                    format!("{op} {}{extra}", self.labels[label.0].expect("bound label"))
                }
            });
        }
        let arity = job
            .node
            .list("params")
            .iter()
            .take_while(|p| !matches!(p.js_kind(), "RestElement" | "AssignmentPattern"))
            .count();
        let self_name = job
            .self_name
            .map_or_else(|| "none".into(), |s| format!("some {}", quote(s)));
        let span = job.source.map_or_else(String::new, |n| {
            let (offset, count) = n.span();
            format!("source := some ({}, {offset}, {count}), ", self.source_file)
        });
        let mode = if job.strict { "" } else { "strict := false, " };
        let initializer = if matches!(job.node.js_kind(), "PropertyDefinition" | "StaticBlock") {
            "classInitializer := true, "
        } else {
            ""
        };
        format!(
            "{{ name := {}, form := .{}, arity := {arity}, selfName := {self_name}, {mode}{initializer}{span}body := #[\n    {}] }}",
            quote(&job.name),
            job.form,
            ops.join(",\n    ")
        )
    }
}

pub(crate) fn emit(
    root: Node,
    source: &str,
    namespace: &str,
    certify: bool,
    script: bool,
) -> Result<String> {
    let exports = exports(root)?;
    let proof = if certify {
        Some(certificate::certificate(source).ok_or_else(|| {
            root.reject(
                "JS_CERTIFICATE",
                "The exact module bytes are outside the certified heap grammars.",
            )
        })?)
    } else {
        None
    };
    // A direct single-file invocation has a fixed logical ID. Import
    // expressions can resolve its own namespace or reject unknown IDs.
    if !script && root.all().any(|n| n.js_kind() == "ImportExpression") {
        let mut names = Vec::new();
        if root
            .list("body")
            .iter()
            .any(|s| s.js_kind().starts_with("Export"))
        {
            names.extend(exports.iter().map(|(e, b)| (e.clone(), 0, b.clone())));
            names.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
        }
        let input = ModuleInput {
            root,
            path: "main.js",
            source,
            load_error: None,
            requests: vec![],
            spaces: vec![],
            imports: vec![],
            exports: names,
        };
        return linked(&[input], &[0], &exports, namespace).map_err(|(_, e)| e);
    }
    let mut jobs = vec![Job {
        node: root,
        source: None,
        name: String::new(),
        form: "module",
        self_name: None,
        strict: !script || strict_directive(root),
    }];
    let mut bodies = vec![];
    let mut async_main = false;
    while bodies.len() < jobs.len() {
        let job = jobs[bodies.len()].clone();
        let mut builder = Builder::new(&mut jobs, 0);
        builder.script = script;
        builder.strict = job.strict;
        builder.completion = script && bodies.is_empty();
        builder.body(&job)?;
        if bodies.is_empty() {
            async_main = builder.uses_await;
        }
        bodies.push(builder.finish(&job));
    }
    let goal = if script { "script" } else { "module" };
    let identity = format!("-- ECMAScript {goal} SHA-256: {:x}", Sha256::digest(source));
    let mut plan = if script {
        ", script := true"
    } else if async_main {
        ", asyncMain := true"
    } else {
        ""
    }
    .to_owned();
    plan.push_str(&dynamic::catalog(
        std::iter::once(root),
        &mut jobs,
        &mut bodies,
    ));
    Ok(assemble(
        namespace,
        &identity,
        &bodies,
        &exports,
        &source_literal(source),
        &plan,
        proof.as_deref(),
    ))
}

pub(super) type Resolved = (String, usize, String);

pub(super) struct ModuleInput<'a> {
    pub root: Node<'a>,
    pub path: &'a str,
    pub source: &'a str,
    pub load_error: Option<&'static str>,
    pub requests: Vec<usize>,
    pub spaces: Vec<(String, usize)>,
    pub imports: Vec<Resolved>,
    pub exports: Vec<Resolved>,
}

fn resolved_names(names: &[Resolved]) -> String {
    names
        .iter()
        .map(|(name, file, local)| format!("({}, {file}, {})", quote(name), quote(local)))
        .collect::<Vec<_>>()
        .join(", ")
}

impl ModuleInput<'_> {
    fn record(&self, (hoist, evaluate): (usize, usize), has_tla: bool) -> String {
        let spaces = self
            .spaces
            .iter()
            .map(|(name, target)| format!("({}, {target})", quote(name)))
            .collect::<Vec<_>>()
            .join(", ");
        let failure = self
            .load_error
            .map_or_else(String::new, |kind| format!("loadError := some .{kind}, "));
        format!(
            "{{ path := {}, hoist := {hoist}, evaluate := {evaluate}, requests := {:?}, hasTLA := {has_tla}, {failure}spaces := [{spaces}], imports := [{}], exports := [{}] }}",
            quote(self.path),
            self.requests,
            resolved_names(&self.imports),
            resolved_names(&self.exports)
        )
    }
}

pub(super) fn linked(
    inputs: &[ModuleInput<'_>],
    order: &[usize],
    exports: &[(String, String)],
    namespace: &str,
) -> std::result::Result<String, (usize, crate::Rejection)> {
    // Module streams occupy the leading positions. Nested functions in
    // every module share the same index space and keep their source file.
    let mut jobs: Vec<_> = inputs
        .iter()
        .map(|m| Job {
            node: m.root,
            source: None,
            name: String::new(),
            form: "module",
            self_name: None,
            strict: true,
        })
        .collect();
    let mut files: Vec<_> = (0..jobs.len()).collect();
    let mut records = vec![];
    let mut bodies = vec![];
    while bodies.len() < jobs.len() {
        let index = bodies.len();
        let job = jobs[index].clone();
        let file = files[index];
        let mut builder = Builder::new(&mut jobs, file);
        if let Some(m) = inputs.get(index) {
            let bounds = if m.path.ends_with(".json") {
                builder.linked_json()
            } else {
                builder.linked_body(job.node).map_err(|e| (file, e))?
            };
            records.push(m.record(bounds, builder.uses_await));
        } else {
            builder.body(&job).map_err(|e| (file, e))?;
        }
        bodies.push(builder.finish(&job));
        files.resize(jobs.len(), file);
    }
    let identity = inputs
        .iter()
        .enumerate()
        .map(|(i, m)| {
            format!(
                "-- ECMAScript module {i} SHA-256: {:x}",
                Sha256::digest(m.source)
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    let sources = inputs
        .iter()
        .map(|m| source_literal(m.source))
        .collect::<Vec<_>>()
        .join(", ");
    let mut plan = format!(
        ",\n    modules := #[{}], order := {order:?}",
        records.join(",\n      ")
    );
    plan.push_str(&dynamic::catalog(
        inputs.iter().map(|m| m.root),
        &mut jobs,
        &mut bodies,
    ));
    Ok(assemble(
        namespace, &identity, &bodies, exports, &sources, &plan, None,
    ))
}

fn assemble(
    namespace: &str,
    identity: &str,
    bodies: &[String],
    exports: &[(String, String)],
    sources: &str,
    plan: &str,
    proof: Option<&str>,
) -> String {
    let mut out = String::from("import Leaner.Source.Heap\n");
    if proof.is_some() {
        out.push_str("import Leaner.Source.Heap.Certified\n");
    }
    writeln!(out, "\n{identity}\nnamespace {namespace}").unwrap();
    let pairs = exports
        .iter()
        .map(|(e, b)| format!("({}, {})", quote(e), quote(b)))
        .collect::<Vec<_>>();
    // Give each function its own declaration, keeping elaboration independent
    // of the number of nested functions in the module.
    for (i, body) in bodies.iter().enumerate() {
        writeln!(
            out,
            "\nprivate def ts_function{i} : _root_.Leaner.Source.Heap.Function :=\n  {body}"
        )
        .unwrap();
    }
    let code = (0..bodies.len())
        .map(|i| format!("ts_function{i}"))
        .collect::<Vec<_>>()
        .join(", ");
    let heap = "_root_.Leaner.Source.Heap";
    writeln!(out, "\ndef ts_program : {heap}.Program :=").unwrap();
    writeln!(
        out,
        "  {{ code := #[{code}], exports := [{}], sources := #[{sources}]{plan} }}",
        pairs.join(", ")
    )
    .unwrap();
    writeln!(
        out,
        "\ndef ts_init : {heap}.State :=\n  {heap}.instantiate ts_program"
    )
    .unwrap();
    for (e, _) in exports {
        writeln!(out, "\ndef «{}» (args : List _root_.Leaner.Source.Value) : {heap}.State :=\n  {heap}.entry ts_program {} args",
            safe_name(e), quote(e)).unwrap();
    }
    if let Some(theorems) = proof {
        out.push_str(theorems);
    }
    writeln!(out, "\nend {namespace}").unwrap();
    out
}
