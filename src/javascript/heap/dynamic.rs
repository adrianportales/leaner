//! Literal source fragments share the program's function index space, but
//! keep separate UTF-16 source spans. A syntax error is a runtime outcome.
use super::{Builder, Job, Node, Result, source_literal};

fn function<'a>(
    node: Node<'a>,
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
    jobs.push(Job {
        node,
        source: Some(node),
        name: "anonymous".into(),
        form,
        // CreateDynamicFunction gives the function a name property only.
        self_name: None,
        strict: super::strict_directive(node.get("body")),
    });
    while bodies.len() < jobs.len() {
        let job = jobs[bodies.len()].clone();
        let mut builder = Builder::new(jobs, owner);
        builder.source_file = source_file;
        builder.script = true;
        builder.strict = job.strict;
        builder.body(&job)?;
        bodies.push(builder.finish(&job));
    }
    Ok(())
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
            let entry = if let Some(definition) = fragment.child("definition") {
                let index = jobs.len();
                if function(definition, file, owner, jobs, bodies).is_err() {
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
                "{{ owner := {owner}, source := {code}, split := {split}, entry := {entry} }}"
            ));
        }
    }
    if fragments.is_empty() {
        String::new()
    } else {
        format!(",\n    fragments := #[{}]", fragments.join(",\n      "))
    }
}
