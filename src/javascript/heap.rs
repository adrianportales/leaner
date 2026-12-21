//! Strict ECMAScript lowering for Leaner.Source.Heap. Control flow uses
//! absolute instruction indices. Every abrupt transfer also knows how many
//! lexical scopes, iterator records and exception frames it crosses.
mod classes;
mod declarations;
mod expressions;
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

fn export_name(n: Node) -> Result<String> {
    match n.kind() {
        "Identifier" => Ok(n.identifier()?.into()),
        "string" => String::from_utf16(n.units()).map_err(|_| unsupported(n)),
        _ => Err(unsupported(n)),
    }
}

fn exports(root: Node) -> Result<Vec<(String, String)>> {
    let mut names = vec![];
    let mut internal = vec![];
    for s in root.list("body") {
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
        Ok(internal)
    } else {
        Ok(names)
    }
}

impl<'a, 'b> Builder<'a, 'b> {
    fn new(jobs: &'b mut Vec<Job<'a>>) -> Self {
        Self {
            jobs,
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
        if node.asynchronous() {
            return Err(unsupported(node));
        }
        let form = if node.generator() { "generator" } else { form };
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
            format!("source := some (0, {offset}, {count}), ")
        });
        format!(
            "{{ name := {}, form := .{}, arity := {arity}, selfName := {self_name}, {span}body := #[\n    {}] }}",
            quote(&job.name),
            job.form,
            ops.join(",\n    ")
        )
    }
}

pub(crate) fn emit(root: Node, source: &str, namespace: &str) -> Result<String> {
    let exports = exports(root)?;
    let mut jobs = vec![Job {
        node: root,
        source: None,
        name: String::new(),
        form: "module",
        self_name: None,
    }];
    let mut bodies = vec![];
    while bodies.len() < jobs.len() {
        let job = jobs[bodies.len()].clone();
        let mut builder = Builder::new(&mut jobs);
        builder.body(&job)?;
        bodies.push(builder.finish(&job));
    }
    let mut out = format!(
        "import Leaner.Source.Heap\n\n-- ECMAScript module SHA-256: {:x}\nnamespace {namespace}\n",
        Sha256::digest(source)
    );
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
    writeln!(out,"\ndef ts_program : _root_.Leaner.Source.Heap.Program :=\n  {{ code := #[{code}], exports := [{}], sources := #[{}] }}",pairs.join(", "),source_literal(source)).unwrap();
    writeln!(out,"\ndef ts_init : _root_.Leaner.Source.Heap.State :=\n  _root_.Leaner.Source.Heap.instantiate ts_program").unwrap();
    for (e, _) in exports {
        writeln!(out,"\ndef «{}» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=\n  _root_.Leaner.Source.Heap.entry ts_program {} args",safe_name(&e),quote(&e)).unwrap();
    }
    writeln!(out, "\nend {namespace}").unwrap();
    Ok(out)
}
