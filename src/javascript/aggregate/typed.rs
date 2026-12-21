//! Fixed typed arrays with no aliased buffer. The result of a write is the
//! value before storage conversion, even when the index is out of bounds.
use super::{Aggregate, Field, Node, Result, Scope, digits, is, methods, sequence, unsupported};

enum Index<'a> {
    Static(Option<&'a str>),
    Dynamic(String),
}

#[derive(Clone, Copy)]
pub(super) struct Kind<'a> {
    callee: Node<'a>,
    pub(super) op: &'static str,
    width: usize,
}

impl<'a> Kind<'a> {
    fn parse(callee: Node<'a>) -> Result<Self> {
        let (op, width) = match callee.identifier()? {
            "Uint8Array" => ("uint8", 1),
            "Uint8ClampedArray" => ("uint8Clamped", 1),
            "Int8Array" => ("int8", 1),
            "Uint16Array" => ("uint16", 2),
            "Int16Array" => ("int16", 2),
            "Uint32Array" => ("uint32", 4),
            "Int32Array" => ("int32", 4),
            "BigInt64Array" => ("bigInt64", 8),
            "BigUint64Array" => ("bigUint64", 8),
            "Float16Array" => ("float16", 2),
            "Float32Array" => ("float32", 4),
            "Float64Array" => ("float64", 8),
            _ => return Err(unsupported(callee)),
        };
        Ok(Self { callee, op, width })
    }

    pub(super) fn require_intrinsic(self, scope: &Scope) -> Result<()> {
        if !scope.intrinsic(self.callee.text()) {
            return Err(unsupported(self.callee));
        }
        Ok(())
    }

    pub(super) fn zero(self) -> &'static str {
        if matches!(self.op, "bigInt64" | "bigUint64") {
            "(.lit (.bigint 0))"
        } else {
            "(.lit (.number .zero))"
        }
    }

    pub(super) fn metadata(self, key: &[u16], length: usize) -> Option<usize> {
        if is(key, "byteLength") {
            Some(self.width * length)
        } else if is(key, "byteOffset") {
            Some(0)
        } else if is(key, "BYTES_PER_ELEMENT") {
            Some(self.width)
        } else {
            None
        }
    }
}

impl Scope<'_> {
    pub(in crate::javascript) fn element_size(&self, e: Node) -> Result<String> {
        let kind = Kind::parse(e.get("object"))?;
        kind.require_intrinsic(self)?;
        Ok(format!("(.lit (.number (.ofNat {})))", kind.width))
    }

    pub(super) fn typed_layout<'b>(&self, e: Node<'b>) -> Result<Aggregate<'b>> {
        let kind = Kind::parse(e.get("callee"))?;
        let length = match e.list("arguments").as_slice() {
            [] => 0,
            [literal] if literal.kind() == "ArrayExpression" => {
                let mut layout = self.layout(*literal)?;
                layout.typed = Some(kind);
                return Ok(layout);
            }
            // Materialize one hidden slot per element, never an arbitrary
            // allocation requested by an input expression.
            [count] => count
                .constant()
                .filter(|x| *x <= 1024.0)
                .ok_or_else(|| unsupported(*count))? as usize,
            _ => return Err(unsupported(e)),
        };
        let fields = (0..length)
            .map(|i| Field {
                key: digits(i as u64),
                slot: self.temp(),
                init: None,
            })
            .collect();
        Ok(Aggregate {
            array: true,
            fields,
            typed: Some(kind),
            internal: None,
            vector: None,
            arguments: false,
        })
    }

    pub(in crate::javascript) fn typed_assignment(
        &self,
        e: Node,
        target: Node,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        if target.kind() != "ComputedMember" {
            return Ok(None);
        }
        let base = target.get("object");
        if base.kind() != "Identifier" {
            return Ok(None);
        }
        let Some(a) = self.aggregate(base.text()) else {
            return Ok(None);
        };
        let Some(kind) = a.typed else { return Ok(None) };

        steps.push(format!("(.evaluate (.read \"{}\"))", base.text()));
        let property = target.get("property");
        let index = if property.constant().is_some()
            || property.kind() == "bigint"
            || (property.kind() == "string" && methods::index(property.units()) < u32::MAX)
        {
            Index::Static(a.field(&super::key(target)?))
        } else if self.numeric_key(property) {
            let value = self.expr(property, steps)?;
            Index::Dynamic(self.save(steps, value))
        } else {
            return Err(unsupported(property));
        };
        let read = match &index {
            Index::Static(Some(slot)) => format!("(.read \"{slot}\")"),
            Index::Static(None) => super::UNDEFINED.into(),
            Index::Dynamic(key) => a.select(key),
        };
        let op = e.operator();
        if matches!(op, "&&=" | "||=" | "??=") {
            let result = self.temp();
            steps.push(format!("(.declare \"{result}\" true {read})"));
            let out = format!("(.read \"{result}\")");
            let guard = match op {
                "&&=" => out.clone(),
                "||=" => format!("(.negated {out})"),
                _ => format!("(.bin .eq {out} (.lit .null))"),
            };
            let mut taken = Vec::new();
            let value = self.expr(e.get("right"), &mut taken)?;
            taken.push(format!("(.assign \"{result}\" {value})"));
            self.typed_store(a, kind, &index, &out, &mut taken);
            steps.push(format!("(.branch {guard} {} .skip)", sequence(&taken)));
            return Ok(Some(out));
        }
        let mut previous = None;
        let value = match op {
            "++" | "--" => {
                if !e.prefix() {
                    previous = Some(self.save(steps, format!("(.unary .numeric {read})")));
                }
                let op = if op == "++" { "inc" } else { "dec" };
                format!("(.unary .{op} {read})")
            }
            "=" => self.expr(e.get("right"), steps)?,
            _ => self.binary(e, op.trim_end_matches('='), read, e.get("right"), steps)?,
        };
        let result = self.save(steps, value);
        self.typed_store(a, kind, &index, &result, steps);
        Ok(Some(previous.unwrap_or(result)))
    }

    fn typed_store(
        &self,
        a: &Aggregate,
        kind: Kind,
        index: &Index,
        value: &str,
        steps: &mut Vec<String>,
    ) {
        fn store(fields: &[Field], base: usize, index: &str, value: &str) -> String {
            match fields {
                [] => ".skip".to_owned(),
                [f] => format!(
                    "(.branch (.bin .eq {index} (.lit (.bigint {base}))) (.assign \"{}\" {value}) .skip)",
                    f.slot
                ),
                _ => {
                    let (l, r) = fields.split_at(fields.len() / 2);
                    let mid = base + l.len();
                    format!(
                        "(.branch (.bin .lt {index} (.lit (.bigint {mid}))) {} {})",
                        store(l, base, index, value),
                        store(r, mid, index, value)
                    )
                }
            }
        }
        // IntegerIndexedElementSet converts even invalid-index writes.
        let converted = format!("(.typed .{} {value})", kind.op);
        match index {
            Index::Static(Some(slot)) => steps.push(format!("(.assign \"{slot}\" {converted})")),
            Index::Static(None) => steps.push(format!("(.evaluate {converted})")),
            Index::Dynamic(key) => {
                let stored = self.save(steps, converted);
                steps.push(store(&a.fields, 0, key, &stored));
            }
        }
    }
}
