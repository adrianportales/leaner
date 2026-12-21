//! Keep the name environment, private names and delayed element code
//! separate. In particular a computed key is evaluated once, in the
//! surrounding execution context, with the inner class binding in its TDZ.
use super::{Builder, HashSet, Job, Node, Result, UNDEFINED, quote, unsupported};

pub(super) fn private_name(key: Node<'_>) -> String {
    quote(&format!("#{}", key.text()))
}

impl<'a> Builder<'a, '_> {
    fn class_code(
        &mut self,
        node: Node<'a>,
        name: &str,
        form: &'static str,
        source: Option<Node<'a>>,
    ) -> usize {
        let i = self.jobs.len();
        self.jobs.push(Job {
            node,
            source,
            name: name.into(),
            form,
            self_name: None,
            strict: true,
        });
        i
    }

    pub(super) fn class(&mut self, n: Node<'a>, inferred: &str, dynamic: bool) -> Result<()> {
        let id = n.child("id").map(Node::identifier).transpose()?;
        let elements = n.get("body").list("body");
        self.enter();
        let outer = self.strict;
        if !outer {
            // Heritage and computed property names execute in this frame.
            self.reserve("*strict*", false);
            self.strict = true;
        }
        if let Some(name) = id {
            self.reserve(name, false);
        }
        let form = if let Some(parent) = n.child("superClass") {
            self.expression(parent)?;
            "derivedClass"
        } else {
            "baseClass"
        };
        let mut declared = HashSet::new();
        let mut ctor = n;
        for &e in &elements {
            if let Some(key) = e.child("key")
                && key.js_kind() == "PrivateIdentifier"
                && declared.insert(key.text())
            {
                self.emit(format!(".privateName {}", private_name(key)));
            }
            if e.declaration_kind() == "constructor" {
                ctor = e.get("value");
            }
        }
        let index = self.class_code(ctor, id.unwrap_or(inferred), form, Some(n));
        self.emit(format!(".classStart {index} {}", dynamic && id.is_none()));
        for e in elements {
            if e.declaration_kind() == "constructor" {
                continue;
            }
            if e.js_kind() == "StaticBlock" {
                let index = self.class_code(e, "", "method", None);
                self.emit(format!(".closure {index}"));
                self.emit(".classBlock");
                continue;
            }
            self.property_name(e)?;
            match e.js_kind() {
                "MethodDefinition" => {
                    let mode = match e.declaration_kind() {
                        "method" => "method",
                        "get" => "getter",
                        "set" => "setter",
                        _ => return Err(unsupported(e)),
                    };
                    self.method(e, mode)?;
                    self.emit(format!(".classMethod .{mode} {}", e.is_static()));
                }
                "PropertyDefinition" => {
                    if e.has("value") {
                        let index = self.class_code(e, "", "method", None);
                        self.emit(format!(".closure {index}"));
                    } else {
                        self.emit(UNDEFINED);
                    }
                    self.emit(format!(".classField {}", e.is_static()));
                }
                _ => return Err(unsupported(e)),
            }
        }
        if let Some(name) = id {
            self.emit(".dup 0");
            self.emit(format!(".init {}", quote(name)));
        }
        self.emit(".classFinish");
        self.leave();
        self.strict = outer;
        Ok(())
    }

    pub(super) fn field_value(&mut self, value: Node<'a>) -> Result<()> {
        if !value.has("id")
            && matches!(
                value.js_kind(),
                "ClassExpression" | "ArrowFunctionExpression" | "FunctionExpression"
            )
        {
            // The hidden argument is the already converted property name.
            self.emit(".param 0");
            self.property_value(value)?;
            self.emit(".swap");
            self.emit(".pop");
        } else {
            self.expression(value)?;
        }
        Ok(())
    }

    pub(super) fn property_value(&mut self, value: Node<'a>) -> Result<()> {
        if value.js_kind() == "ClassExpression" {
            // NamedEvaluation has to precede the class's static fields.
            self.class(value, "", true)?;
        } else {
            self.expression(value)?;
            if !value.has("id")
                && matches!(
                    value.js_kind(),
                    "FunctionExpression" | "ArrowFunctionExpression"
                )
            {
                self.emit(".inferName");
            }
        }
        Ok(())
    }
}
