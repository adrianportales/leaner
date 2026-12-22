//! Literal source fragments share the program's function index space, but
//! keep separate UTF-16 source spans. A syntax error is a runtime outcome.
use super::{Builder, Job, Node, Result, source_literal};

fn function<'a>(
    node: Node<'a>,
    eval: Option<&crate::ast::EvalContext>,
    source_file: usize,
    owner: usize,
    jobs: &mut Vec<Job<'a>>,
    bodies: &mut Vec<String>,
) -> Result<()> {
    let form = match (node.asynchronous(), node.generator()) {
        (true, true) => "asyncGenerator",
        (true, false) => "asyncFn",
        (false, true) => "generator",
        (false, false) => "ordinary",
    };
    let index = jobs.len();
    jobs.push(Job {
        node,
        source: Some(node),
        name: if eval.is_some() {
            String::new()
        } else {
            "anonymous".into()
        },
        form: if eval.is_some() { "module" } else { form },
        // CreateDynamicFunction gives the function a name property only.
        self_name: None,
        strict: if let Some(ctx) = eval {
            ctx.strict_caller || super::strict_directive(node)
        } else {
            super::strict_directive(node.get("body"))
        },
    });
    while bodies.len() < jobs.len() {
        let job = jobs[bodies.len()].clone();
        let mut builder = Builder::new(jobs, owner);
        builder.source_file = source_file;
        builder.script = true;
        builder.strict = job.strict;
        if eval.is_some() && index == bodies.len() {
            builder.evaluation(job.node)?;
        } else {
            builder.body(&job)?;
        }
        bodies.push(builder.finish(&job));
    }
    Ok(())
}

fn requirements(c: &crate::ast::EvalContext) -> String {
    let goal = if c.strict_caller {
        "strictEval"
    } else {
        "eval"
    };
    let names: Vec<_> = c.private_names.iter().map(String::as_str).collect();
    let mut fields = vec![];
    for (flag, key) in [
        (c.new_target, "newTarget"),
        (c.super_property, "superProperty"),
        (c.super_call, "superCall"),
        (c.arguments, "arguments"),
    ] {
        if flag {
            fields.push(format!("{key} := true"));
        }
    }
    if !names.is_empty() {
        fields.push(format!("privateNames := {}", super::strings(&names)));
    }
    if fields.is_empty() {
        format!(", goal := .{goal}")
    } else {
        format!(", goal := .{goal}, needs := {{ {} }}", fields.join(", "))
    }
}

fn source(units: &[u16]) -> String {
    if let Ok(s) = String::from_utf16(units) {
        format!("_root_.Leaner.Source.Heap.utf16 {}", source_literal(&s))
    } else {
        format!("{units:?}")
    }
}

pub(super) fn catalog<'a>(
    roots: impl ExactSizeIterator<Item = Node<'a>>,
    jobs: &mut Vec<Job<'a>>,
    bodies: &mut Vec<String>,
) -> String {
    let files = roots.len();
    let mut fragments = vec![];
    for (owner, root) in roots.enumerate() {
        for fragment in root.list("fragments") {
            let file = files + fragments.len();
            let code = source(fragment.units());
            let split = fragment.fragment_split();
            let eval = fragment.eval_context();
            let context = eval.map(requirements).unwrap_or_default();
            let entry = if let Some(definition) = fragment.child("definition") {
                let index = jobs.len();
                if function(definition, eval, file, owner, jobs, bodies).is_err() {
                    // The syntactic hint may refer to an unrelated, shadowed
                    // constructor. Only a matching intrinsic call needs code.
                    jobs.truncate(index);
                    bodies.truncate(index);
                    continue;
                }
                format!("some {index}")
            } else {
                "none".into()
            };
            fragments.push(format!(
                "{{ owner := {owner}, source := {code}, split := {split}, entry := {entry}{context} }}"
            ));
        }
    }
    if fragments.is_empty() {
        String::new()
    } else {
        format!(",\n    fragments := #[{}]", fragments.join(",\n      "))
    }
}
