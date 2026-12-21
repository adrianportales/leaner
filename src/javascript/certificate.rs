//! Propose witnesses only. Lean independently checks the entire byte list,
//! entry, derivation and definitional equality to the actual emitted body.
use crate::ast::Node;
use crate::names::safe_name;

const GRANT: &str = "export function grant(available, requested) {\n    if (available <= 0n || requested <= 0n)\n        return 0n;\n    return requested <= available ? requested : available;\n}\n";

pub(super) struct Witness {
    pub module: &'static str,
    pub theorem: String,
}

fn operator(token: &str) -> Option<&'static str> {
    Some(match token {
        "+" => "add",
        "-" => "sub",
        "*" => "mul",
        "/" => "div",
        "%" => "rem",
        _ => return None,
    })
}

// Produce both canonical spelling and a proposed independent source tree.
fn formula(e: Node) -> Option<(String, String)> {
    match e.kind() {
        "Identifier" if e.text() == "a" => Some(("a".into(), ".first".into())),
        "Identifier" if e.text() == "b" => Some(("b".into(), ".second".into())),
        "bigint" => Some((format!("{}n", e.text()), format!("(.lit {})", e.text()))),
        "BinaryExpression" => {
            let token = e.operator();
            let op = operator(token)?;
            let (l, x) = formula(e.get("left"))?;
            let (r, y) = formula(e.get("right"))?;
            Some((
                format!("({l} {token} {r})"),
                format!("(.binary .{op} {x} {y})"),
            ))
        }
        _ => None,
    }
}

fn predicate(e: Node) -> Option<String> {
    let cond = e.kind() == "ConditionalExpression";
    let test = if cond { e.get("test") } else { e };
    if test.kind() != "BinaryExpression" {
        return None;
    }
    let op = match test.operator() {
        "<" => "lt",
        "<=" => "le",
        ">" => "gt",
        ">=" => "ge",
        "===" => "strictEq",
        "!==" => "strictNe",
        "==" => "eq",
        "!=" => "ne",
        _ => return None,
    };
    let (_, x) = formula(test.get("left"))?;
    let (_, y) = formula(test.get("right"))?;
    if cond {
        let (_, yes) = formula(e.get("consequent"))?;
        let (_, no) = formula(e.get("alternate"))?;
        Some(format!("(.choose .{op} {x} {y} {yes} {no})"))
    } else {
        Some(format!("(.compare .{op} {x} {y})"))
    }
}

pub(super) fn propose(source: &str, name: &str, f: Node) -> Option<Witness> {
    canonical(source, name, f).or_else(|| infix(source, name, f))
}

fn infix(source: &str, name: &str, f: Node) -> Option<Witness> {
    if f.kind() != "FunctionDeclaration"
        || !source.is_ascii()
        || source.contains("//")
        || source.contains("/*")
    {
        return None;
    }
    // This filter only chooses a candidate checker. The Lean parser consumes
    // the original, unmodified bytes, including whitespace and line breaks.
    let compact: String = source
        .chars()
        .filter(|c| !matches!(c, ' ' | '\r' | '\n' | '\t'))
        .collect();
    let expr = compact
        .strip_prefix(&format!("exportfunction{name}(a,b){{return"))?
        .strip_suffix(";}")?;
    if !expr
        .bytes()
        .all(|b| b"abn0123456789()+-*/%<>=!?:".contains(&b))
    {
        return None;
    }
    let body = f.get("body").list("body");
    let [stmt] = body.as_slice() else {
        return None;
    };
    if stmt.kind() != "ReturnStatement" {
        return None;
    }
    let expression = stmt.child("argument")?;
    if let Some(body) = predicate(expression) {
        return Some(witness(
            "Predicate",
            source,
            name,
            "Predicate.Correct",
            &format!(" {body}"),
            "Predicate.certify (by decide) rfl",
        ));
    }
    let (_, term) = formula(expression)?;
    Some(witness(
        "Infix",
        source,
        name,
        "Infix.Correct",
        &format!(" {term}"),
        "Infix.certify (by decide) rfl",
    ))
}

fn canonical(source: &str, name: &str, f: Node) -> Option<Witness> {
    let (module, predicate, proof) = match name {
        "negate" | "flip" => {
            let p = ["value", "x"].into_iter().find(|p| {
                source == format!("export function {name}({p}) {{\n    return !{p};\n}}\n")
            })?;
            (
                "Certified",
                "Certified.BooleanCorrect",
                format!("Certified.boolean (parameter := \"{p}\") (by decide) rfl"),
            )
        }
        "grant" if source == GRANT => (
            "Certified",
            "Certified.BigIntCorrect",
            "Certified.bigint (form := .grant) (by decide) rfl rfl".into(),
        ),
        _ => {
            if !name
                .strip_prefix("compute")?
                .bytes()
                .all(|b| b.is_ascii_digit())
            {
                return None;
            }
            let body = f.get("body").list("body");
            let [stmt] = body.as_slice() else {
                return None;
            };
            if stmt.kind() != "ReturnStatement" {
                return None;
            }
            let e = stmt.child("argument")?;
            let (text, term) = formula(e)?;
            if source == format!("export function {name}(a, b) {{\n    return {text};\n}}\n") {
                return Some(witness(
                    "Formula",
                    source,
                    name,
                    "Formula.Correct",
                    &format!(" {term}"),
                    "Formula.certify (by decide) rfl",
                ));
            }
            let token = e.operator();
            let op = operator(token)?;
            if source != format!("export function compute(a, b) {{\n    return a {token} b;\n}}\n")
            {
                return None;
            }
            (
                "Certified",
                "Certified.BigIntCorrect",
                format!("Certified.bigint (form := .compute .{op}) (by decide) rfl rfl"),
            )
        }
    };
    Some(witness(module, source, name, predicate, "", &proof))
}

fn witness(
    module: &'static str,
    source: &str,
    name: &str,
    predicate: &str,
    term: &str,
    proof: &str,
) -> Witness {
    let bytes = source
        .as_bytes()
        .chunks(16)
        .map(|line| {
            line.iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect::<Vec<_>>()
        .join(",\n      ");
    let target = safe_name(name);
    let theorem = format!(
        "
open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem {target}_correct :
    {predicate}
      [{bytes}] \"{name}\"{term} «{target}» :=
  {proof}
"
    );
    Witness { module, theorem }
}
