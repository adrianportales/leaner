//! Array results with runtime lengths. An expression that returns a new
//! array allocates fresh storage. A mutating method returns the receiver,
//! so it can be chained but cannot silently become an independent copy.
use super::{Aggregate, Node, Result, Scope, unsupported};

pub(super) fn method(e: Node<'_>) -> Option<(Node<'_>, &str)> {
    if e.kind() != "CallExpression" {
        return None;
    }
    let callee = e.get("callee");
    if callee.kind() != "MemberExpression" {
        return None;
    }
    Some((callee.get("object"), callee.get("property").text()))
}

pub(super) fn mutator(e: Node<'_>) -> Option<(Node<'_>, &str)> {
    method(e).filter(|(_, op)| matches!(*op, "fill" | "reverse" | "sort" | "copyWithin"))
}

pub(super) fn resizer(e: Node<'_>) -> Option<(Node<'_>, &str)> {
    method(e).filter(|(_, op)| matches!(*op, "pop" | "push" | "shift" | "unshift" | "splice"))
}

impl Aggregate<'_> {
    pub(super) fn ordinary_array(&self) -> bool {
        self.array && self.typed.is_none() && !self.arguments
    }
}

impl Scope<'_> {
    pub(super) fn new_vector(&self, steps: &mut Vec<String>) -> Aggregate<'static> {
        let slot = self.temp();
        steps.push(format!("(.reserve \"{slot}\" false)"));
        Aggregate::stored(slot, false)
    }

    // During declaration collection only choose a representation. Recheck
    // all intrinsic names after installing later lexical shadows.
    pub(super) fn vector_result(&self, e: Node) -> bool {
        if e.kind() == "ArrayExpression" {
            return e
                .list("elements")
                .iter()
                .any(|el| el.kind() == "SpreadElement");
        }
        let Some((obj, op)) = method(e) else {
            return false;
        };
        match op {
            "map" | "filter" => true,
            "split" | "toReversed" | "toSorted" | "toSpliced" | "with" | "splice" => true,
            "keys" | "values" => obj.kind() == "Identifier" && obj.text() == "Object",
            "of" | "from" => obj.kind() == "Identifier" && obj.text() == "Array",
            // String and Array both have slice and concat. A primitive
            // receiver must stay on the string path.
            "slice" | "concat" => {
                obj.kind() == "ArrayExpression"
                    || (obj.kind() == "Identifier" && self.aggregate(obj.text()).is_some())
                    || mutator(obj).is_some()
                    || self.vector_result(obj)
            }
            _ => false,
        }
    }

    pub(in crate::javascript) fn array_effect(
        &self,
        e: Node,
        steps: &mut Vec<String>,
    ) -> Result<bool> {
        if self.vector_result(e) || mutator(e).is_some() || self.collection_result(e).is_some() {
            self.data(e, steps)?;
            return Ok(true);
        }
        Ok(false)
    }

    pub(super) fn properties(
        &self,
        e: Node,
        keys: bool,
        skip_nullish: bool,
        steps: &mut Vec<String>,
    ) -> Result<String> {
        if let Some(layout) = self.data(e, steps)? {
            if layout.array {
                let a = layout.reference();
                return Ok(if keys {
                    format!("(.keys {a})")
                } else {
                    format!("(.drop {a} 0)")
                });
            }
            let fields = layout.enumerable();
            if keys {
                let values = fields
                    .iter()
                    .map(|f| format!("(.string {:?})", f.key))
                    .collect::<Vec<_>>();
                return Ok(format!("(.literal [{}])", values.join(", ")));
            }
            let slots = fields.iter().map(|f| &f.slot).collect::<Vec<_>>();
            return Ok(format!("(.drop (.slots {slots:?}) 0)"));
        }
        let v = self.expr(e, steps)?;
        let slot = self.save_slot(steps, v);
        Ok(format!("(.properties \"{slot}\" {keys} {skip_nullish})"))
    }

    // Spread materializes immediately, so subsequent arguments cannot
    // change its values. In concat a normal array argument is instead read
    // after all arguments have been evaluated.
    fn segments(
        &self,
        items: &[Node],
        concat: bool,
        steps: &mut Vec<String>,
    ) -> Result<Vec<String>> {
        let mut parts = Vec::new();
        let mut scalars = Vec::new();
        for &item in items {
            let spread = item.kind() == "SpreadElement";
            let input = if spread { item.get("argument") } else { item };
            let part = if spread {
                if let Some(view) = self.consume_collection(input, steps)? {
                    if !scalars.is_empty() {
                        parts.push(format!("(.slots {scalars:?})"));
                        scalars.clear();
                    }
                    parts.push(view);
                    continue;
                }
                let builder = if let Some(layout) = self.data(input, steps)? {
                    if !layout.array {
                        return Err(unsupported(input));
                    }
                    format!("(.drop {} 0)", layout.reference())
                } else {
                    let v = self.expr(input, steps)?;
                    let slot = self.save_slot(steps, v);
                    format!("(.points \"{slot}\")")
                };
                let dest = self.new_vector(steps).reference();
                steps.push(format!("(.makeArray {dest} {builder})"));
                dest
            } else if concat && let Some(layout) = self.data(item, steps)? {
                if !layout.ordinary_array() {
                    return Err(unsupported(item));
                }
                layout.reference()
            } else {
                let v = self.expr(item, steps)?;
                scalars.push(self.save_slot(steps, v));
                continue;
            };
            if !scalars.is_empty() {
                parts.push(format!("(.slots {scalars:?})"));
                scalars.clear();
            }
            parts.push(part);
        }
        if !scalars.is_empty() {
            parts.push(format!("(.slots {scalars:?})"));
        }
        Ok(parts)
    }

    pub(in crate::javascript) fn vector_args(
        &self,
        args: &[Node],
        steps: &mut Vec<String>,
    ) -> Result<String> {
        let parts = self.segments(args, false, steps)?;
        match parts.as_slice() {
            [] => Ok("(.slots [])".into()),
            [one] => Ok(one.clone()),
            _ => {
                let dest = self.new_vector(steps).reference();
                steps.push(format!(
                    "(.makeArray {dest} (.concat [{}]))",
                    parts.join(", ")
                ));
                Ok(dest)
            }
        }
    }

    fn resizable(&self, obj: Node, steps: &mut Vec<String>) -> Result<String> {
        let Some(layout) = self.data(obj, steps)? else {
            return Err(unsupported(obj));
        };
        if !layout.ordinary_array() {
            return Err(unsupported(obj));
        }
        if layout.vector.is_some() {
            return Ok(layout.reference());
        }
        // A fixed literal created here has no other visible reference.
        // Named receivers are promoted during declaration collection.
        if obj.kind() != "ArrayExpression" {
            return Err(unsupported(obj));
        }
        let dest = self.new_vector(steps).reference();
        steps.push(format!(
            "(.makeArray {dest} (.drop {} 0))",
            layout.reference()
        ));
        Ok(dest)
    }

    pub(super) fn resize_result(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let (obj, op) = resizer(e).ok_or_else(|| unsupported(e))?;
        let a = self.resizable(obj, steps)?;
        let args = self.vector_args(&e.list("arguments"), steps)?;
        if matches!(op, "pop" | "shift") {
            let last = op == "pop";
            let i = if last { "(.ofInt (-1))" } else { ".zero" };
            let value = self.save(
                steps,
                format!("(.arrayOp .at {a} (.lit (.number {i})) (.lit .undefined) false)"),
            );
            steps.push(format!("(.makeArray {a} (.removeEnd {a} {last}))"));
            Ok(value)
        } else {
            let parts = if op == "push" {
                format!("{a}, {args}")
            } else {
                format!("{args}, {a}")
            };
            steps.push(format!("(.makeArray {a} (.concat [{parts}]))"));
            Ok(format!("(.arrayLength {a})"))
        }
    }

    pub(super) fn vector_build(&self, e: Node, dest: &str, steps: &mut Vec<String>) -> Result<()> {
        if e.kind() == "ArrayExpression" {
            let parts = self.segments(&e.list("elements"), false, steps)?;
            steps.push(format!(
                "(.makeArray {dest} (.concat [{}]))",
                parts.join(", ")
            ));
            return Ok(());
        }
        let (obj, op) = method(e).ok_or_else(|| unsupported(e))?;
        let args = e.list("arguments");
        let builder = match op {
            "map" | "filter" => {
                self.iterate_method(e, Some(dest), steps)?;
                return Ok(());
            }
            "splice" => {
                let a = self.resizable(obj, steps)?;
                let args = self.vector_args(&args, steps)?;
                steps.push(format!("(.makeArray {dest} (.removed {a} {args}))"));
                steps.push(format!("(.makeArray {a} (.transform .splice {a} {args}))"));
                return Ok(());
            }
            "keys" | "values"
                if obj.text() == "Object" && self.intrinsic("Object") && args.len() == 1 =>
            {
                self.properties(args[0], op == "keys", false, steps)?
            }
            "of" if obj.text() == "Array" && self.intrinsic("Array") => {
                format!("(.drop {} 0)", self.vector_args(&args, steps)?)
            }
            "from" if obj.text() == "Array" && self.intrinsic("Array") && args.len() == 1 => {
                if let Some(view) = self.consume_collection(args[0], steps)? {
                    format!("(.drop {view} 0)")
                } else if let Some(layout) = self.data(args[0], steps)? {
                    if !layout.array {
                        return Err(unsupported(args[0]));
                    }
                    format!("(.drop {} 0)", layout.reference())
                } else {
                    let v = self.expr(args[0], steps)?;
                    let slot = self.save_slot(steps, v);
                    format!("(.fromPrimitive \"{slot}\")")
                }
            }
            "split" => {
                let v = self.expr(obj, steps)?;
                let receiver = self.save_slot(steps, format!("(.unary .requireBase {v})"));
                let args = self.vector_args(&args, steps)?;
                format!("(.split \"{receiver}\" {args})")
            }
            _ => {
                let Some(layout) = self.data(obj, steps)? else {
                    return Err(unsupported(e));
                };
                if !layout.ordinary_array() {
                    return Err(unsupported(obj));
                }
                let a = layout.reference();
                if op == "concat" {
                    let mut parts = vec![a];
                    parts.extend(self.segments(&args, true, steps)?);
                    format!("(.concat [{}])", parts.join(", "))
                } else {
                    let op = match op {
                        "toSorted" => "sort",
                        "toReversed" => "reverse",
                        "with" => "«with»",
                        "slice" | "toSpliced" => op,
                        _ => return Err(unsupported(e)),
                    };
                    let args = self.vector_args(&args, steps)?;
                    format!("(.transform .{op} {a} {args})")
                }
            }
        };
        steps.push(format!("(.makeArray {dest} {builder})"));
        Ok(())
    }
}
