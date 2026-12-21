//! A chain short-circuits all remaining accesses up to its own syntactic
//! boundary. Each step consumes one saved value. Subscripts and arguments
//! are evaluated only on the taken branch.
use super::{Node, Result, Scope, UNDEFINED, sequence, unsupported};

struct Access<'a> {
    member: Node<'a>,
    call: Option<Node<'a>>,
}

impl Access<'_> {
    fn node(&self) -> Node<'_> {
        self.call.unwrap_or(self.member)
    }

    fn guarded(&self) -> bool {
        self.member.optional() || self.call.is_some_and(Node::optional)
    }
}

impl Scope<'_> {
    pub(super) fn chain(&self, expression: Node, steps: &mut Vec<String>) -> Result<String> {
        let mut cursor = expression;
        let mut accesses = Vec::new();
        loop {
            let (member, call) = match cursor.kind() {
                "CallExpression" if cursor.get("callee").kind() == "MemberExpression" => {
                    (cursor.get("callee"), Some(cursor))
                }
                "MemberExpression" | "ComputedMember" => (cursor, None),
                _ => break,
            };
            accesses.push(Access { member, call });
            cursor = member.get("object");
        }
        accesses.reverse();
        // Direct optional calls can refer only to statically present module
        // functions and intrinsics. Ordinary lowering rejects dynamic calls.
        let Some(first) = accesses.iter().position(Access::guarded) else {
            return self.expr(expression, steps);
        };
        let mut rest = &accesses[first..];
        let mut base = rest[0].member.get("object");
        // A known allocation or intrinsic cannot be nullish. Reuse its
        // ordinary access, including evaluation of its TDZ guard.
        if matches!(
            base.kind(),
            "ArrayExpression" | "ObjectExpression" | "NewExpression" | "RegExp"
        ) || (base.kind() == "Identifier"
            && (self.aggregate(base.text()).is_some()
                || (matches!(
                    base.text(),
                    "Number"
                        | "Math"
                        | "String"
                        | "Object"
                        | "BigInt"
                        | "Array"
                        | "JSON"
                        | "ArrayBuffer"
                ) && self.intrinsic(base.text()))))
        {
            base = rest[0].node();
            rest = &rest[1..];
        }
        let initial = self.expr(base, steps)?;
        if rest.is_empty() {
            return Ok(initial);
        }
        let slot = self.temp();
        let read = format!("(.read \"{slot}\")");
        steps.push(format!("(.declare \"{slot}\" true {initial})"));
        let stop = format!("(.assign \"{slot}\" {UNDEFINED})");
        let mut suffix = None;
        for access in rest.iter().rev() {
            let member = access.member;
            let prop = member.get("property");
            let mut body = Vec::new();
            let value = if let Some(call) = access.call {
                self.primitive_method(call, Some(&read), &mut body)?
                    .ok_or_else(|| unsupported(call))?
            } else if member.kind() == "MemberExpression" && prop.text() == "length" {
                format!("(.unary .length {read})")
            } else if member.kind() == "ComputedMember" && self.numeric_key(prop) {
                let key = self.expr(prop, &mut body)?;
                format!("(.numericIndex {read} {key})")
            } else {
                return Err(unsupported(member));
            };
            body.push(format!("(.assign \"{slot}\" {value})"));
            if let Some(next) = suffix {
                body.push(next);
            }
            let mut code = sequence(&body);
            // In x.trim?.() the lookup on null must still throw. A non-null
            // primitive without that method skips argument evaluation.
            if access.call.is_some_and(Node::optional) {
                let kind = match prop.text() {
                    "toString" | "valueOf" => None,
                    "toFixed" | "toPrecision" | "toExponential" => Some("number"),
                    _ => Some("string"),
                };
                if let Some(kind) = kind {
                    let units = kind.encode_utf16().collect::<Vec<_>>();
                    let ty = format!("(.unary .typeOf (.unary .requireBase {read}))");
                    code = format!(
                        "(.branch (.bin .strictEq {ty} (.lit (.string {units:?}))) {code} {stop})"
                    );
                }
            }
            if member.optional() {
                code = format!("(.branch (.bin .eq {read} (.lit .null)) {stop} {code})");
            }
            suffix = Some(code);
        }
        steps.extend(suffix);
        Ok(read)
    }
}
