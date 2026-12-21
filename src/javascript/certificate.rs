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
fn formula(e: Node, a: &str, b: &str) -> Option<(String, String)> {
    match e.kind() {
        "Identifier" if e.text() == a => Some((a.into(), ".first".into())),
        "Identifier" if e.text() == b => Some((b.into(), ".second".into())),
        "bigint" if !e.non_decimal() => {
            Some((format!("{}n", e.text()), format!("(.lit {})", e.text())))
        }
        "BinaryExpression" => {
            let token = e.operator();
            let op = operator(token)?;
            let (l, x) = formula(e.get("left"), a, b)?;
            let (r, y) = formula(e.get("right"), a, b)?;
            Some((
                format!("({l} {token} {r})"),
                format!("(.binary .{op} {x} {y})"),
            ))
        }
        _ => None,
    }
}

fn predicate(e: Node, a: &str, b: &str) -> Option<String> {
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
    let (_, x) = formula(test.get("left"), a, b)?;
    let (_, y) = formula(test.get("right"), a, b)?;
    if cond {
        let (_, yes) = formula(e.get("consequent"), a, b)?;
        let (_, no) = formula(e.get("alternate"), a, b)?;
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
    let params = f.list("params");
    let [x, y] = params.as_slice() else {
        return None;
    };
    let a = x.identifier().ok()?;
    let b = y.identifier().ok()?;
    let expr = compact
        .strip_prefix(&format!("exportfunction{name}({a},{b}){{return"))?
        .strip_suffix(";}")?;
    if !expr
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%<>=!?:".contains(&c))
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
    let named = a != "a" || b != "b";
    let (term, module, claim, proof) = if let Some(body) = predicate(expression, a, b) {
        if named {
            (
                body,
                "Named",
                "Named.PredicateCorrect",
                "Named.certifyPredicate",
            )
        } else {
            (body, "Predicate", "Predicate.Correct", "Predicate.certify")
        }
    } else {
        let (_, term) = formula(expression, a, b)?;
        if named {
            (term, "Named", "Named.Correct", "Named.certify")
        } else {
            (term, "Infix", "Infix.Correct", "Infix.certify")
        }
    };
    let args = if named {
        format!(" \"{a}\" \"{b}\" {term}")
    } else {
        format!(" {term}")
    };
    Some(witness(
        module,
        source,
        name,
        claim,
        &args,
        &format!("{proof} (by decide) rfl"),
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
            let (text, term) = formula(e, "a", "b")?;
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
