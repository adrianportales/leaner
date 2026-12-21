//! Propose witnesses for exact strict modules. Lean reads the raw bytes,
//! identifies the entire heap program and wrapper, and checks the symbolic
//! VM reduction for all inputs. Interpolation is limited to fixed words,
//! checked integer tokens and ASCII identifiers.

mod expressions;

const HEAP: &str = "_root_.Leaner.Source.Heap";
const CERT: &str = "_root_.Leaner.Source.Heap.Certified";
const PROOF: &str = "certify (by decide +kernel) rfl rfl (by\n    intro x y\n    heap_refl)";

// Limit source-token proof costs by counting digits in the written radix.
// The update profile also renders the number back to decimal in Lean.
// Mathematical BigInt parameters have no size restriction in the theorem.
const MAX_LITERAL_DIGITS: usize = 512;

fn operator(token: &str) -> Option<&'static str> {
    Some(match token {
        "+" => "add",
        "-" => "sub",
        "*" => "mul",
        _ => return None,
    })
}

fn emit(source: &str, name: &str, claim: &str, shape: &str, proof: &str, result: &str) -> String {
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
    format!(
        "
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem {name}_correct :
    {CERT}.{claim}
      [{bytes}] {shape} ts_program «{name}» :=
  {CERT}.{proof}

theorem {name}_result {result}
"
    )
}

fn update(source: &str) -> Option<String> {
    let (params, body) = source
        .strip_prefix("export function update(")?
        .split_once(") {\n")?;
    let (token, rest) = body
        .strip_prefix(
            "    const box = { value: start };\n    const alias = box;\n    alias.value ",
        )?
        .split_once("= ")?;
    let op = operator(token)?;
    let (rhs, end) = rest.split_once(";\n    ")?;
    let (exit, relation, theorem) = match end {
        "return box.value;\n}\n" => ("normal", "Returns", "returns"),
        "throw box.value;\n}\n" => ("abrupt", "Throws", "throws"),
        _ => return None,
    };
    let (amount, binders, args, y) = match (params, rhs) {
        ("start, delta", "delta") => (
            ".delta".to_owned(),
            "start delta",
            ".bigint start, .bigint delta",
            "delta",
        ),
        ("start", literal) => {
            let n = literal.strip_suffix('n')?;
            if n.is_empty()
                || n.len() > MAX_LITERAL_DIGITS
                || !n.bytes().all(|b| b.is_ascii_digit())
                || (n.len() > 1 && n.starts_with('0'))
            {
                return None;
            }
            (format!("(.literal {n})"), "start", ".bigint start", n)
        }
        _ => return None,
    };
    let shape = format!("(.update .{op} {amount} .{exit})");
    let result = format!(
        "({binders} : Int) :
    {HEAP}.{relation} («update» [{args}]) (.prim (.bigint (start {token} {y}))) :=
  update_correct.{theorem} start {y} rfl"
    );
    Some(emit(source, "update", "Correct", &shape, PROOF, &result))
}

fn twice(source: &str) -> Option<String> {
    let sign = source
        .strip_prefix(
            "export function twice(start) {\n    let n = start;\n    const bump = () => ",
        )?
        .strip_suffix("n;\n    bump();\n    return bump();\n}\n")?;
    let (increment, op) = match sign {
        "++" => (true, "+"),
        "--" => (false, "-"),
        _ => return None,
    };
    let result = format!(
        "(start : Int) :
    {HEAP}.Returns («twice» [.bigint start]) (.prim (.bigint (start {op} 2))) :=
  twice_correct.returns start 0 rfl"
    );
    Some(emit(
        source,
        "twice",
        "Correct",
        &format!("(.twice {increment})"),
        PROOF,
        &result,
    ))
}

fn arithmetic(source: &str) -> Option<String> {
    let token = source
        .strip_prefix("export function compute(a, b) {\n    return a ")?
        .strip_suffix(" b;\n}\n")?;
    if matches!(token, "/" | "%") {
        let (op, method) = if token == "/" {
            ("div", "tdiv")
        } else {
            ("rem", "tmod")
        };
        let result = format!(
            "(a b : Int) (nonzero : b ≠ 0) :
    {HEAP}.Returns («compute» [.bigint a, .bigint b]) (.prim (.bigint (a.{method} b))) :=
  compute_correct.returns a b (if_neg nonzero)

theorem compute_zero (a : Int) :
    {CERT}.ThrowsRangeError («compute» [.bigint a, .bigint 0]) :=
  compute_correct.rangeError a 0 rfl"
        );
        // Split the divisor just far enough for the kernel to see its
        // zero test without unfolding arithmetic on symbolic magnitudes.
        return Some(emit(
            source,
            "compute",
            "ArithmeticCorrect",
            &format!(".{op}"),
            "arithmetic (by decide +kernel) rfl rfl (by
    intro x y
    cases y with
    | ofNat n => cases n <;> heap_refl
    | negSucc n => heap_refl)",
            &result,
        ));
    }
    let op = operator(token)?;
    let result = format!(
        "(a b : Int) :
    {HEAP}.Returns («compute» [.bigint a, .bigint b]) (.prim (.bigint (a {token} b))) :=
  compute_correct.returns a b rfl"
    );
    Some(emit(
        source,
        "compute",
        "ArithmeticCorrect",
        &format!(".{op}"),
        "arithmetic (by decide +kernel) rfl rfl (by\n    intro x y\n    heap_refl)",
        &result,
    ))
}

fn boolean(source: &str) -> Option<String> {
    for name in ["negate", "flip"] {
        for p in ["value", "x"] {
            if source == format!("export function {name}({p}) {{\n    return !{p};\n}}\n") {
                let result = format!(
                    "(b : Bool) :
    {HEAP}.Returns («{name}» [.bool b]) (.bool (!b)) :=
  ({name}_correct.target b).returns"
                );
                return Some(emit(
                    source,
                    name,
                    "BooleanCorrect",
                    &format!("\"{name}\" \"{p}\""),
                    "boolean (by decide +kernel) rfl rfl (by\n    intro b\n    heap_refl)",
                    &result,
                ));
            }
        }
    }
    None
}

pub(super) fn certificate(source: &str) -> Option<String> {
    update(source)
        .or_else(|| twice(source))
        .or_else(|| arithmetic(source))
        .or_else(|| boolean(source))
        .or_else(|| expressions::propose(source))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fixture(params: &str, token: &str, rhs: &str, end: &str) -> String {
        format!(
            "export function update({params}) {{\n    const box = {{ value: start }};\n    const alias = box;\n    alias.value {token}= {rhs};\n    {end} box.value;\n}}\n"
        )
    }

    #[test]
    fn proposes_exact_alias_forms_and_claims() {
        for (token, op) in [("+", "add"), ("-", "sub"), ("*", "mul")] {
            for (end, how, relation) in [
                ("return", "normal", "Returns"),
                ("throw", "abrupt", "Throws"),
            ] {
                for (params, rhs, term) in [
                    ("start, delta", "delta", ".delta"),
                    ("start", "0n", "(.literal 0)"),
                    ("start", "27n", "(.literal 27)"),
                ] {
                    let src = fixture(params, token, rhs, end);
                    let proof = certificate(&src).unwrap();
                    assert!(proof.contains(&format!("(.update .{op} {term} .{how})")));
                    assert!(proof.contains(&format!("{HEAP}.{relation} («update»")));
                    let (bytes, _) = proof.split_once("] ").unwrap();
                    let encoded = bytes.split_once('[').unwrap().1;
                    let actual = encoded.split(',').map(|x| x.trim().parse::<u8>().unwrap());
                    assert!(actual.eq(src.bytes()));
                }
            }
        }
    }

    #[test]
    fn rejects_changes_to_scope_and_layout() {
        let src = fixture("start, delta", "+", "delta", "return");
        for bad in [
            src.replace("const alias", "let alias"),
            src.replace("alias.value", "box.value"),
            src.replace("return ", "return\n"),
            src.replace("const box", "/*comment*/const box"),
            src.replace("value: start", "value: delta"),
            src.replace('\n', "\r\n"),
            src.trim_end().to_owned(),
            format!("{src}export {{}};\n"),
            fixture("start", "+", "delta", "return"),
            fixture("start, delta", "-", "3n", "throw"),
        ] {
            assert!(certificate(&bad).is_none(), "{bad}");
        }
    }

    #[test]
    fn accepts_only_bounded_canonical_decimal_tokens() {
        let literal = |token: &str| certificate(&fixture("start", "*", token, "throw"));
        for bad in [
            "n", "0", "-2n", "00n", "01n", "2_3n", "0xfn", "1.1n", "٢n", "1);n",
        ] {
            assert!(literal(bad).is_none(), "{bad}");
        }
        let limit = "9".repeat(MAX_LITERAL_DIGITS);
        assert!(literal(&format!("{limit}n")).is_some());
        assert!(literal(&format!("{limit}9n")).is_none());
    }

    #[test]
    fn captures_the_two_arrow_calls() {
        let src = "export function twice(start) {\n    let n = start;\n    const bump = () => ++n;\n    bump();\n    return bump();\n}\n";
        for (sign, flag) in [("++", true), ("--", false)] {
            let proof = certificate(&src.replace("++", sign)).unwrap();
            assert!(proof.contains(&format!("(.twice {flag})")));
        }
        for bad in [src.replace("++n", "n++"), src.replace("    bump();\n", "")] {
            assert!(certificate(&bad).is_none());
        }
    }

    #[test]
    fn reuses_exact_scalar_grammars() {
        let arithmetic = |token: &str| {
            certificate(&format!(
                "export function compute(a, b) {{\n    return a {token} b;\n}}\n"
            ))
        };
        for token in ["+", "-", "*", "/", "%"] {
            let claim = arithmetic(token).unwrap();
            assert!(claim.contains("ArithmeticCorrect"));
            assert_eq!(claim.contains("compute_zero"), matches!(token, "/" | "%"));
        }
        assert!(arithmetic("**").is_none());
        for name in ["negate", "flip"] {
            for p in ["value", "x"] {
                let text = format!("export function {name}({p}) {{\n    return !{p};\n}}\n");
                assert!(certificate(&text).unwrap().contains("BooleanCorrect"));
                assert!(certificate(&text.replace('!', "~")).is_none());
            }
        }
    }
}
