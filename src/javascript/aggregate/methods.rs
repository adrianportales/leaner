//! Intrinsics that can inspect a fixed layout without exposing its identity.
use super::{Aggregate, Field, Node, Result, Scope, UNDEFINED, unsupported};
use std::collections::HashMap;

// OrdinaryOwnPropertyKeys puts canonical array indices first, then
// non-index strings in creation order. 2^32-1 is not an array index.
pub(super) fn index(key: &[u16]) -> u32 {
    if key.is_empty() || key.len() > 10 || (key.len() > 1 && key[0] == 48) {
        return u32::MAX;
    }
    key.iter()
        .try_fold(0u32, |acc, &unit| {
            let digit = unit.checked_sub(48).filter(|n| *n < 10)?;
            acc.checked_mul(10)?.checked_add(u32::from(digit))
        })
        .unwrap_or(u32::MAX)
}

impl Aggregate<'_> {
    pub(super) fn enumerable(&self) -> Vec<&Field<'_>> {
        let mut fields = Vec::new();
        let mut positions = HashMap::new();
        for field in &self.fields {
            let index = *positions.entry(&field.key).or_insert_with(|| {
                fields.push(field);
                fields.len() - 1
            });
            fields[index] = field;
        }
        fields.sort_by_key(|f| index(&f.key));
        fields
    }

    fn json(&self) -> String {
        if let Some(internal) = &self.internal {
            return internal.json();
        }
        if self.array && self.typed.is_none() {
            return format!("(.jsonArray {})", self.reference());
        }
        let entries = self
            .enumerable()
            .into_iter()
            .map(|f| format!("({:?}, \"{}\")", f.key, f.slot))
            .collect::<Vec<_>>();
        format!("(.jsonRecord [{}])", entries.join(", "))
    }
}

impl Scope<'_> {
    pub(in crate::javascript) fn data_call(
        &self,
        e: Node,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        let callee = e.get("callee");
        if callee.kind() != "MemberExpression" {
            return Ok(None);
        }
        let obj = callee.get("object");
        let name = callee.get("property").identifier()?;
        let args = e.list("arguments");
        if let Some(value) = self.special_call(obj, name, &args, steps)? {
            return Ok(Some(value));
        }
        if matches!(
            name,
            "reduce"
                | "reduceRight"
                | "some"
                | "every"
                | "find"
                | "findIndex"
                | "findLast"
                | "findLastIndex"
                | "forEach"
        ) {
            return self.iterate_method(e, None, steps).map(Some);
        }
        if matches!(name, "pop" | "shift" | "push" | "unshift") {
            return self.resize_result(e, steps).map(Some);
        }
        if obj.kind() == "Identifier" && self.intrinsic(obj.text()) {
            match (obj.text(), name) {
                ("JSON", "stringify") if args.len() <= 1 => {
                    let Some(&arg) = args.first() else {
                        return Ok(Some(UNDEFINED.into()));
                    };
                    if let Some(layout) = self.data(arg, steps)? {
                        if layout.arguments {
                            return Err(unsupported(arg));
                        }
                        return Ok(Some(layout.json()));
                    }
                    return Ok(Some(format!("(.jsonValue {})", self.expr(arg, steps)?)));
                }
                ("Array", "isArray") | ("ArrayBuffer", "isView") | ("Object", "hasOwn") => {
                    let data = match args.first() {
                        Some(&arg) => self.data(arg, steps)?,
                        None => None,
                    };
                    let mut base = UNDEFINED.to_owned();
                    if data.is_none()
                        && let Some(&arg) = args.first()
                    {
                        let value = self.expr(arg, steps)?;
                        base = self.save(steps, value);
                    }
                    let mut key = UNDEFINED.to_owned();
                    for (i, &arg) in args.iter().enumerate().skip(1) {
                        let value = self.expr(arg, steps)?;
                        if i == 1 && name == "hasOwn" {
                            key = self.save(steps, value);
                        } else {
                            steps.push(format!("(.evaluate {value})"));
                        }
                    }
                    if name != "hasOwn" {
                        let matches = data.is_some_and(|a| {
                            a.array && !a.arguments && a.typed.is_some() == (name == "isView")
                        });
                        return Ok(Some(format!("(.lit (.bool {matches}))")));
                    }
                    if let Some(a) = data {
                        if a.vector.is_some() {
                            let own = format!("(.arrayOwn {} {key})", a.reference());
                            return Ok(Some(if a.arguments {
                                // Strict arguments objects have their own poison-pill callee.
                                format!("(.orElse {own} (.ownKey [[99,97,108,108,101,101]] {key}))")
                            } else {
                                own
                            }));
                        }
                        let mut keys: Vec<_> = a.fields.iter().map(|f| f.key.as_slice()).collect();
                        if a.array && a.typed.is_none() {
                            keys.push(&[108, 101, 110, 103, 116, 104]);
                        }
                        return Ok(Some(format!("(.ownKey {keys:?} {key})")));
                    }
                    return Ok(Some(format!("(.primitiveOwn {base} {key})")));
                }
                _ => (),
            }
        }
        if !matches!(
            name,
            "join" | "toString" | "includes" | "indexOf" | "lastIndexOf" | "at"
        ) {
            return Ok(None);
        }
        let Some(a) = self.data(obj, steps)? else {
            return Ok(None);
        };
        if !a.array || a.arguments {
            return Err(unsupported(e));
        }
        // Array.prototype.toString calls join with no arguments. Ignored
        // extra arguments may mutate a slot or throw before the call.
        let op = if name == "toString" { "join" } else { name };
        if args.iter().any(|arg| arg.kind() == "SpreadElement") {
            let values = self.vector_args(&args, steps)?;
            let values = if name == "toString" {
                "(.slots [])"
            } else {
                &values
            };
            return Ok(Some(format!(
                "(.arrayApply .{op} {} {values})",
                a.reference()
            )));
        }
        let mut values = [UNDEFINED.to_owned(), UNDEFINED.to_owned()];
        for (i, &arg) in args.iter().enumerate() {
            let value = self.expr(arg, steps)?;
            if i < 2 && name != "toString" {
                values[i] = self.save(steps, value);
            } else {
                steps.push(format!("(.evaluate {value})"));
            }
        }
        Ok(Some(format!(
            "(.arrayOp .{op} {} {} {} {})",
            a.reference(),
            values[0],
            values[1],
            args.len() >= 2
        )))
    }
}
