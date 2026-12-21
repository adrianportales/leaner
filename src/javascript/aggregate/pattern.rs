//! Flat binding patterns. Initializers evaluate completely before the first
//! binding, but a later property or iterator element is read only after any
//! earlier default has run.
use super::{Node, Result, Scope, UNDEFINED, digits, is, literal_key, sequence, unsupported};

struct Part<'a> {
    key: Vec<u16>,
    target: Node<'a>,
    fallback: Option<Node<'a>>,
}

fn parts(pattern: Node) -> Result<Vec<Part>> {
    let array = pattern.kind() == "ArrayPattern";
    let items = match pattern.kind() {
        "ArrayPattern" => pattern.list("elements"),
        "ObjectPattern" => pattern.list("properties"),
        _ => return Err(unsupported(pattern)),
    };
    let mut result = Vec::new();
    for (i, item) in items.into_iter().enumerate() {
        let (key, mut target) = if array {
            (digits(i as u64), item)
        } else if item.kind() == "Property" {
            (literal_key(item.get("key"), false)?, item.get("value"))
        } else {
            return Err(unsupported(item));
        };
        let fallback = if target.kind() == "AssignmentPattern" {
            let value = target.get("right");
            target = target.get("left");
            Some(value)
        } else {
            None
        };
        if !matches!(target.kind(), "Identifier" | "Elision") {
            return Err(unsupported(target));
        }
        result.push(Part {
            key,
            target,
            fallback,
        });
    }
    Ok(result)
}

pub(in crate::javascript) fn bound_names(pattern: Node<'_>) -> Result<Vec<&str>> {
    if pattern.kind() == "Identifier" {
        return Ok(vec![pattern.identifier()?]);
    }
    Ok(parts(pattern)?
        .into_iter()
        .filter(|p| p.target.kind() != "Elision")
        .map(|p| p.target.text())
        .collect())
}

impl Scope<'_> {
    fn fallback(&self, value: String, default: Node, steps: &mut Vec<String>) -> Result<String> {
        let slot = self.temp();
        let read = format!("(.read \"{slot}\")");
        steps.push(format!("(.declare \"{slot}\" true {value})"));
        let mut branch = Vec::new();
        let init = self.expr(default, &mut branch)?;
        branch.push(format!("(.assign \"{slot}\" {init})"));
        steps.push(format!(
            "(.branch (.bin .strictEq {read} {UNDEFINED}) {} .skip)",
            sequence(&branch)
        ));
        Ok(read)
    }

    pub(in crate::javascript) fn pattern(
        &self,
        d: Node,
        kind: &str,
        reserved: bool,
        steps: &mut Vec<String>,
    ) -> Result<()> {
        let pattern = d.get("id");
        let source = d.child("init").ok_or_else(|| unsupported(d))?;
        let literal;
        let aggregate = if matches!(source.kind(), "ArrayExpression" | "ObjectExpression") {
            literal = self.layout(source)?;
            literal.initialize(self, steps, false)?;
            Some(&literal)
        } else if source.kind() == "Identifier"
            && let Some(a) = self.aggregate(source.text())
        {
            steps.push(format!("(.evaluate (.read \"{}\"))", source.text()));
            Some(a)
        } else {
            None
        };
        let array = pattern.kind() == "ArrayPattern";
        if array && aggregate.is_some_and(|a| !a.array) {
            return Err(unsupported(source));
        }
        let mut primitive = String::new();
        let mut counter = String::new();
        if aggregate.is_none() {
            let input = self.expr(source, steps)?;
            let op = if array {
                "requireString"
            } else {
                "requireBase"
            };
            primitive = self.save(steps, format!("(.unary .{op} {input})"));
            if array {
                counter = self.temp();
                steps.push(format!(
                    "(.declare \"{counter}\" true (.lit (.number .zero)))"
                ));
            }
        }
        for Part {
            key,
            target,
            fallback,
        } in parts(pattern)?
        {
            let mut value = if let Some(a) = aggregate {
                a.read_key(target, &key)?
            } else if array {
                let index = format!("(.read \"{counter}\")");
                let unit = self.save(
                    steps,
                    format!("(.stringOp .iteratorElement {primitive} {index} {UNDEFINED})"),
                );
                // Advance one Unicode code point. An exhausted iterator
                // continues to produce undefined for subsequent bindings.
                let width = format!("(.unary .length (.coalesce {unit} (.lit (.string []))))");
                steps.push(format!(
                    "(.assign \"{counter}\" (.bin .add {index} {width}))"
                ));
                unit
            } else if is(&key, "length") {
                format!("(.unary .length {primitive})")
            } else {
                let n = String::from_utf16_lossy(&key)
                    .parse::<u64>()
                    .map_err(|_| unsupported(target))?;
                if digits(n) != key {
                    return Err(unsupported(target));
                }
                format!("(.unary (.index {n}) {primitive})")
            };
            if target.kind() == "Elision" {
                continue;
            }
            if let Some(default) = fallback {
                value = self.fallback(value, default, steps)?;
            }
            let name = target.identifier()?;
            steps.push(match kind {
                "var" => format!("(.assign \"{name}\" {value})"),
                "let" | "const" if reserved => format!("(.initialize \"{name}\" {value})"),
                "let" | "const" => format!("(.declare \"{name}\" {} {value})", kind == "let"),
                _ => return Err(unsupported(d)),
            });
        }
        Ok(())
    }
}
