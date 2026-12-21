//! A shared call table for a closed set of functions. Entry points receive a
//! list of values, while calls within the table use the machine's call frame.
use super::{Cell, HashMap, HashSet, Node, RefCell, Result, Scope, certificate, functions};
use crate::names::safe_name;
use std::fmt::Write;

struct Body {
    key: Option<String>,
    actuals: bool,
    params: Vec<String>,
    entry: String,
    callee: String,
}

#[derive(Default)]
pub(super) struct Program {
    bodies: Vec<Body>,
    called: RefCell<HashSet<String>>,
}

impl Program {
    pub(super) fn lower(
        &mut self,
        node: Node,
        key: Option<String>,
        globals: &HashMap<&str, super::Callable>,
        constants: &HashMap<&str, String>,
    ) -> Result<()> {
        let mut scope = Scope {
            globals,
            constants,
            locals: Vec::new(),
            aggregates: HashMap::new(),
            numeric: HashSet::new(),
            unsafe_writes: HashSet::new(),
            resized: HashSet::new(),
            callback_result: None,
            fresh: Cell::new(0),
            called: &self.called,
        };
        let (entry, callee) = scope.function(node)?;
        let params = functions::parameter_slots(&node.list("params"));
        self.bodies.push(Body {
            key,
            actuals: functions::needs_actuals(node),
            params,
            entry,
            callee,
        });
        Ok(())
    }

    pub(super) fn render(
        self,
        namespace: &str,
        identity: &str,
        exports: &[(&str, usize)],
        values: &[(&str, String)],
        internal: bool,
        certificate: Option<certificate::Witness>,
    ) -> String {
        let mut out = String::new();
        if let Some(c) = &certificate {
            for module in &c.modules {
                writeln!(out, "import Leaner.Source.Local.{module}").unwrap();
            }
        } else {
            out.push_str("import Leaner.Source.Local\n");
        }
        writeln!(out, "\n{identity}\nnamespace {namespace}").unwrap();
        if internal {
            out.push_str(
                "\n-- Internal verification entry points. This module declares no exports.\n",
            );
        }
        for (name, value) in values {
            writeln!(
                out,
                "\ndef «{}» : _root_.Leaner.Source.Value :=\n  {value}",
                safe_name(name)
            )
            .unwrap();
        }
        let called = self.called.into_inner();
        if !called.is_empty() {
            writeln!(out,"\nprivate def ts_moduleFunctions (entry : _root_.Leaner.Source.Local.Stmt) : _root_.Leaner.Source.Local.Stmt :=").unwrap();
            for body in &self.bodies {
                if let Some(name) = body.key.as_ref().filter(|n| called.contains(*n)) {
                    let params = body
                        .params
                        .iter()
                        .map(|name| format!("\"{name}\""))
                        .collect::<Vec<_>>()
                        .join(", ");
                    writeln!(
                        out,
                        "  (.withFunction \"{name}\" [{params}] {}",
                        body.callee
                    )
                    .unwrap();
                }
            }
            writeln!(out, "  entry{}", ")".repeat(called.len())).unwrap();
        }
        for &(name, i) in exports {
            let body = &self.bodies[i];
            let args = if body.params.is_empty() && !body.actuals {
                "_args"
            } else {
                "args"
            };
            let wrap = if called.is_empty() {
                ""
            } else {
                "ts_moduleFunctions "
            };
            writeln!(out, "\ndef «{}» ({args} : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=\n  {wrap}{}", safe_name(name), body.entry).unwrap();
        }
        if let Some(c) = certificate {
            out.push_str(&c.theorem);
        }
        writeln!(out, "\nend {namespace}").unwrap();
        out
    }
}
