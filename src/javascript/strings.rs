//! Direct calls to standard primitive methods. Property lookup throws on
//! nullish receivers before argument evaluation. For other missing methods
//! the call fails only after evaluating every argument.
use super::{Node, Result, Scope, UNDEFINED, unsupported};

// These operations can turn one short literal into a huge allocation.
// Bound the requested count without imposing an invented runtime exception.
fn bounded_count(e: Node) -> bool {
    let value = if e.kind() == "UnaryExpression" && e.operator() == "-" {
        e.get("argument")
    } else {
        e
    };
    value.constant().is_some_and(|n| n <= 65536.0)
}

impl Scope<'_> {
    pub(super) fn primitive_method(
        &self,
        e: Node,
        saved: Option<&str>,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        let callee = e.get("callee");
        if callee.kind() != "MemberExpression" {
            return Ok(None);
        }
        let property = callee.get("property").identifier()?;
        if !matches!(
            property,
            "charAt"
                | "charCodeAt"
                | "codePointAt"
                | "at"
                | "slice"
                | "substring"
                | "indexOf"
                | "lastIndexOf"
                | "includes"
                | "startsWith"
                | "endsWith"
                | "trim"
                | "trimStart"
                | "trimEnd"
                | "isWellFormed"
                | "toWellFormed"
                | "toUpperCase"
                | "toLowerCase"
                | "normalize"
                | "replace"
                | "replaceAll"
                | "padStart"
                | "padEnd"
                | "repeat"
                | "concat"
                | "toFixed"
                | "toPrecision"
                | "toExponential"
                | "toString"
                | "valueOf"
        ) {
            return Ok(None);
        }
        let args = e.list("arguments");
        if matches!(property, "repeat" | "padStart" | "padEnd")
            && let Some(count) = args.first()
            && !bounded_count(*count)
        {
            return Err(unsupported(*count));
        }
        let base = if let Some(saved) = saved {
            saved.to_owned()
        } else {
            self.expr(callee.get("object"), steps)?
        };
        let receiver = self.save(steps, format!("(.unary .requireBase {base})"));
        if property == "concat" {
            let values = self.vector_args(&args, steps)?;
            return Ok(Some(format!(
                "(.bin .add (.unary .requireString {receiver}) (.variadic .concat {values}))"
            )));
        }
        let values = if let Some((_, values)) = self.spread_pair(&args, steps)? {
            values
        } else {
            let mut values = Vec::new();
            for arg in args {
                let value = self.expr(arg, steps)?;
                values.push(self.save(steps, value));
            }
            values
        };
        let first = values.first().map_or(UNDEFINED, String::as_str);
        let second = values.get(1).map_or(UNDEFINED, String::as_str);
        Ok(Some(match property {
            "valueOf" => receiver,
            "toString" if values.is_empty() => format!("(.unary .toString {receiver})"),
            "toString" => format!("(.toRadix {receiver} {first})"),
            "toFixed" | "toPrecision" | "toExponential" => {
                format!("(.decimal .{property} {receiver} {first})")
            }
            _ => format!("(.stringOp .{property} {receiver} {first} {second})"),
        }))
    }
}
