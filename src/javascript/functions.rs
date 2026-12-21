//! Strict function entry. External calls get their arguments as a Lean list.
//! Internal calls use the local machine's parameter frame. Both run the same
//! initializers, left to right, before instantiating body declarations.
use super::{Node, Result, Scope, UNDEFINED, sequence};

fn uses_arguments(f: Node) -> bool {
    fn found(n: Node) -> bool {
        n.kind() == "Identifier" && n.text() == "arguments" || n.children().any(found)
    }
    f.kind() != "ArrowFunctionExpression" && found(f)
}

pub(super) fn needs_actuals(f: Node) -> bool {
    f.list("params")
        .last()
        .is_some_and(|p| p.kind() == "RestElement")
        || uses_arguments(f)
}

fn has_defaults(params: &[Node]) -> bool {
    params.iter().any(|p| p.kind() == "AssignmentPattern")
}

pub(super) fn parameter_slots(params: &[Node]) -> Vec<String> {
    let defaults = has_defaults(params);
    params
        .iter()
        .filter(|p| p.kind() != "RestElement")
        .enumerate()
        .map(|(i, p)| {
            if defaults {
                format!("#arg{i}")
            } else {
                p.text().to_owned()
            }
        })
        .collect()
}

impl<'a> Scope<'a> {
    pub(super) fn function(&mut self, f: Node<'a>) -> Result<(String, String)> {
        self.record_writes(f);
        let mut params = f.list("params");
        let rest = if params.last().is_some_and(|p| p.kind() == "RestElement") {
            Some(params.pop().unwrap().get("argument").identifier()?)
        } else {
            None
        };
        let arguments = uses_arguments(f);
        let defaults = has_defaults(&params);
        for p in &params {
            let id = if p.kind() == "AssignmentPattern" {
                p.get("left")
            } else {
                *p
            };
            self.locals.push(id.identifier()?);
        }
        let slots = parameter_slots(&params);
        let mut init = Vec::new();
        if arguments {
            self.bind_vector("arguments", "#actual".into(), true);
            init.push(format!("(.declare \"arguments\" false {UNDEFINED})"));
        }
        if let Some(name) = rest {
            self.bind_vector(name, "#rest".into(), false);
        }
        if defaults {
            for (i, p) in params.iter().enumerate() {
                let name = self.locals[i];
                let arg = format!("(.read \"{}\")", slots[i]);
                if p.kind() == "AssignmentPattern" {
                    let mut yes = Vec::new();
                    let fallback = self.expr(p.get("right"), &mut yes)?;
                    let guard = format!("(.bin .strictEq {arg} {UNDEFINED})");
                    // Reserve all names on entry. In particular, neither the
                    // parameter being initialized nor later ones are readable.
                    init.push(format!("(.reserve \"{name}\" true)"));
                    yes.push(format!("(.initialize \"{name}\" {fallback})"));
                    init.push(format!(
                        "(.branch {guard} {} (.initialize \"{name}\" {arg}))",
                        sequence(&yes)
                    ));
                } else {
                    init.push(format!("(.declare \"{name}\" true {arg})"));
                }
            }
        }

        if let Some(name) = rest {
            init.push("(.reserve \"#rest\" false)".to_owned());
            init.push(format!(
                "(.makeArray (.stored \"#rest\") (.drop (.stored \"#actual\") {}))",
                params.len()
            ));
            init.push(format!("(.declare \"{name}\" true {UNDEFINED})"));
        }

        let b = f.get("body");
        let mut hoisted = Vec::new();
        let mut callee = if b.kind() == "BlockStatement" {
            self.hoist(b, &mut hoisted)?;
            self.block(b)?
        } else {
            let mut steps = Vec::new();
            let result = self.expr(b, &mut steps)?;
            steps.push(format!("(.ret {result})"));
            sequence(&steps)
        };
        for binding in hoisted.into_iter().rev() {
            callee = format!("(.seq {binding}\n    {callee})");
        }
        if !init.is_empty() {
            // Body var/lexical bindings cannot shadow parameter initializers.
            init.push(format!("(.block {callee})"));
            callee = sequence(&init);
        }
        let mut entry = callee.clone();
        for (i, name) in slots.iter().enumerate().rev() {
            let binding = format!("(.declare \"{name}\" true (.lit (args[{i}]?.getD .undefined)))");
            entry = format!("(.seq {binding}\n    {entry})");
        }
        if arguments || rest.is_some() {
            entry = format!(
                "(.seq (.reserve \"#actual\" false) (.seq (.makeArray (.stored \"#actual\") (.literal args))\n    {entry}))"
            );
        }
        Ok((entry, callee))
    }
}
