//! A witness generator for a single named export. The Lean parser
//! independently reads every byte, including whitespace and comments.
//! Generated arithmetic binders are positional to avoid shadowing an
//! export or introducing user-chosen Lean identifiers.

use super::{CERT, HEAP, MAX_LITERAL_DIGITS, emit, operator};
use crate::names::safe_name;

mod branches;

// Bounds on source certificates control kernel reduction and generated
// term sizes. They impose no magnitude restriction on a BigInt input.
const MAX_BYTES: usize = 1024;
const MAX_PARAMETERS: usize = 16;
const MAX_LOCALS: usize = 12;
const MAX_NODES: usize = 64;
const MAX_NESTING: usize = 32;

struct Token<'a> {
    raw: &'a str,
    start: usize,
    newline: bool,
}

fn first(c: u8) -> bool {
    c.is_ascii_alphabetic() || matches!(c, b'_' | b'$')
}

fn part(c: u8) -> bool {
    first(c) || c.is_ascii_digit()
}

fn line(c: u8) -> bool {
    matches!(c, b'\r' | b'\n')
}

fn lex(source: &str) -> Option<Vec<Token<'_>>> {
    if source.len() > MAX_BYTES || !source.is_ascii() {
        return None;
    }
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut at = 0;
    let mut newline = false;
    while let Some(&c) = bytes.get(at) {
        let start = at;
        at += 1;
        match c {
            b' ' | b'\t' | b'\r' | b'\n' | 11 | 12 => {
                newline |= line(c);
                continue;
            }
            b'/' if bytes.get(at) == Some(&b'/') => {
                while bytes.get(at).is_some_and(|b| !line(*b)) {
                    at += 1;
                }
                continue;
            }
            b'/' if bytes.get(at) == Some(&b'*') => {
                at += 1;
                while !bytes[at..].starts_with(b"*/") {
                    newline |= line(*bytes.get(at)?);
                    at += 1;
                }
                at += 2;
                continue;
            }
            _ if part(c) => {
                while bytes.get(at).is_some_and(|b| part(*b)) {
                    at += 1;
                }
            }
            b'+' | b'-' if bytes.get(at) == Some(&c) => return None,
            b'=' | b'!' | b'<' | b'>' if bytes.get(at) == Some(&b'=') => {
                at += 1;
                if matches!(c, b'=' | b'!') && bytes.get(at) == Some(&b'=') {
                    at += 1;
                }
            }
            b'&' | b'|' if bytes.get(at) == Some(&c) => at += 1,
            b'(' | b')' | b'{' | b'}' | b',' | b';' | b'=' | b'+' | b'-' | b'*' | b'!' | b'?'
            | b':' | b'<' | b'>' => {}
            _ => return None,
        }
        tokens.push(Token {
            raw: &source[start..at],
            start,
            newline,
        });
        newline = false;
    }
    Some(tokens)
}

// Keep the original radix, use a lowercase Lean prefix, and remove
// separators only between two digits. There is no fixed-width conversion.
fn numeral(raw: &str) -> Option<String> {
    let token = raw.strip_suffix('n')?;
    let (prefix, radix, digits) = match token.as_bytes() {
        [b'0', b'x' | b'X', ..] => ("0x", 16, &token[2..]),
        [b'0', b'b' | b'B', ..] => ("0b", 2, &token[2..]),
        [b'0', b'o' | b'O', ..] => ("0o", 8, &token[2..]),
        [b'0', _, ..] => return None,
        _ => ("", 10, token),
    };
    let mut out = prefix.to_owned();
    let mut after_digit = false;
    for c in digits.chars() {
        if after_digit && c == '_' {
            after_digit = false;
        } else if c.is_digit(radix) {
            out.push(c);
            after_digit = true;
        } else {
            return None;
        }
    }
    (after_digit && out.len() - prefix.len() <= MAX_LITERAL_DIGITS).then_some(out)
}

const RESTRICTED: &[&str] = &[
    "arguments",
    "await",
    "break",
    "case",
    "catch",
    "class",
    "const",
    "continue",
    "debugger",
    "default",
    "delete",
    "do",
    "else",
    "enum",
    "eval",
    "export",
    "extends",
    "false",
    "finally",
    "for",
    "function",
    "if",
    "implements",
    "import",
    "in",
    "instanceof",
    "interface",
    "let",
    "new",
    "null",
    "package",
    "private",
    "protected",
    "public",
    "return",
    "static",
    "super",
    "switch",
    "this",
    "throw",
    "true",
    "try",
    "typeof",
    "var",
    "void",
    "while",
    "with",
    "yield",
];

struct Term {
    syntax: String,
    value: String,
}

impl Term {
    fn binary(self, symbol: &str, rhs: Self) -> Option<Self> {
        let op = operator(symbol)?;
        Some(Self {
            syntax: format!("(.binary .{op} {} {})", self.syntax, rhs.syntax),
            value: format!("({} {symbol} {})", self.value, rhs.value),
        })
    }
}

struct Reader<'a> {
    tokens: std::vec::IntoIter<Token<'a>>,
    bindings: Vec<&'a str>,
    nodes: usize,
    type_error: bool,
}

impl<'a> Reader<'a> {
    fn peek(&self) -> Option<&'a str> {
        self.tokens.as_slice().first().map(|t| t.raw)
    }

    fn take(&mut self, token: &str) -> bool {
        if self.peek() != Some(token) {
            return false;
        }
        self.tokens.next();
        true
    }

    fn require(&mut self, token: &str) -> Option<usize> {
        let t = self.tokens.next()?;
        (t.raw == token).then_some(t.start)
    }

    fn name(&mut self) -> Option<&'a str> {
        let name = self.tokens.next()?.raw;
        (first(*name.as_bytes().first()?)
            && !RESTRICTED.contains(&name)
            && !self.bindings.contains(&name))
        .then_some(name)
    }

    fn node(&mut self) -> Option<()> {
        self.nodes += 1;
        (self.nodes <= MAX_NODES).then_some(())
    }

    fn unary(&mut self, depth: usize) -> Option<Term> {
        if depth > MAX_NESTING {
            return None;
        }
        let raw = self.tokens.next()?.raw;
        if raw == "(" {
            let e = self.expression(depth + 1)?;
            self.require(")")?;
            return Some(e);
        }
        self.node()?;
        if matches!(raw, "+" | "-") {
            self.type_error |= raw == "+";
            let e = self.unary(depth + 1)?;
            let op = if raw == "+" { "plus" } else { "minus" };
            return Some(Term {
                syntax: format!("(.{op} {})", e.syntax),
                value: format!("({raw}{})", e.value),
            });
        }
        if raw.as_bytes().first()?.is_ascii_digit() {
            let n = numeral(raw)?;
            return Some(Term {
                syntax: format!("(.literal {n})"),
                value: n,
            });
        }
        let index = self.bindings.iter().position(|name| *name == raw)?;
        Some(Term {
            syntax: format!("(.ref \"{raw}\")"),
            value: format!("ts_v{index}"),
        })
    }

    fn product(&mut self, depth: usize) -> Option<Term> {
        let mut e = self.unary(depth)?;
        while self.take("*") {
            self.node()?;
            e = e.binary("*", self.unary(depth)?)?;
        }
        Some(e)
    }

    fn expression(&mut self, depth: usize) -> Option<Term> {
        let mut e = self.product(depth)?;
        while let Some(symbol @ ("+" | "-")) = self.peek() {
            self.tokens.next();
            self.node()?;
            e = e.binary(symbol, self.product(depth)?)?;
        }
        Some(e)
    }

    fn params(&mut self) -> Option<()> {
        self.require("(")?;
        while !self.take(")") {
            if self.bindings.len() >= MAX_PARAMETERS {
                return None;
            }
            let name = self.name()?;
            self.bindings.push(name);
            if !self.take(",") {
                self.require(")")?;
                break;
            }
        }
        Some(())
    }

    fn locals(&mut self) -> Option<(String, String)> {
        let mut decls = Vec::new();
        let mut values = Vec::new();
        while let Some(kind @ ("let" | "const")) = self.peek() {
            self.tokens.next();
            let writable = kind == "let";
            loop {
                if decls.len() >= MAX_LOCALS {
                    return None;
                }
                let name = self.name()?;
                self.require("=")?;
                let init = self.expression(0)?;
                let i = self.bindings.len();
                self.bindings.push(name);
                decls.push(format!("⟨\"{name}\", {writable}, {}⟩", init.syntax));
                values.push(format!("let ts_v{i} : Int := {}", init.value));
                if !self.take(",") {
                    break;
                }
            }
            if !self.take(";") && !self.tokens.as_slice().first()?.newline {
                return None;
            }
        }
        Some((decls.join(",\n        "), values.join("\n        ")))
    }
}

// Both profiles prove the same exact-arity entry and use positional
// binders. An export called rfl shadows Lean's root equality proof.
struct Signature {
    name: String,
    binders: String,
    values: String,
    call: String,
    refl: &'static str,
}

impl Signature {
    fn new(name: &str, arity: usize) -> Self {
        let name = safe_name(name);
        let inputs = (0..arity).map(|i| format!("ts_v{i}")).collect::<Vec<_>>();
        let binders = if arity == 0 {
            String::new()
        } else {
            format!("({} : Int) ", inputs.join(" "))
        };
        let args = inputs
            .iter()
            .map(|s| format!(".bigint {s}"))
            .collect::<Vec<_>>();
        let call = format!("(«{name}» [{}])", args.join(", "));
        let refl = if name == "rfl" { "_root_.rfl" } else { "rfl" };
        Self {
            name,
            binders,
            values: inputs.join(", "),
            call,
            refl,
        }
    }

    fn certificate(&self, source: &str, profile: &str, shape: &str, result: &str) -> String {
        let proof = format!(
            "{profile}.certify (fuel := 512) (by heap_refl) (by heap_refl) {} (by
    intro input
    heap_refl)",
            self.refl
        );
        emit(
            source,
            &self.name,
            &format!("{profile}.Correct"),
            shape,
            &proof,
            result,
        )
    }
}

pub(super) fn propose(source: &str) -> Option<String> {
    let tokens = lex(source)?;
    // A standalone !x belongs to the exact Boolean profiles. Require
    // an actual comparison or branch for the new BigInt selector.
    let branching = tokens.iter().any(|t| branches::trigger(t.raw));
    let mut r = Reader {
        tokens: tokens.into_iter(),
        bindings: Vec::new(),
        nodes: 0,
        type_error: false,
    };
    r.require("export")?;
    let start = r.require("function")?;
    let name = r.name()?;
    r.params()?;
    let arity = r.bindings.len();
    let params = r
        .bindings
        .iter()
        .map(|s| format!("\"{s}\""))
        .collect::<Vec<_>>();
    r.require("{")?;
    if branching {
        return branches::propose(r, source, start, name, &params);
    }
    let (locals, values) = r.locals()?;
    let (how, relation, method) = match r.tokens.next()?.raw {
        "return" => ("normal", "Returns", "returns"),
        "throw" => ("abrupt", "Throws", "throws"),
        _ => return None,
    };
    if r.tokens.as_slice().first()?.newline {
        return None;
    }
    let e = r.expression(0)?;
    r.take(";");
    let length = r.require("}")? + 1 - start;
    if r.tokens.any(|t| t.raw != ";") {
        return None;
    }

    let shape = format!(
        "⟨\"{name}\", [{}], [{locals}], .{how},\n        {}, {start}, {length}⟩",
        params.join(", "),
        e.syntax
    );
    let signature = Signature::new(name, arity);
    let Signature {
        name,
        binders,
        values: inputs,
        call,
        refl,
    } = &signature;
    let (method, goal) = if r.type_error {
        // Every operand is a BigInt. Even in a local initializer, unary
        // plus raises TypeError before a subsequent return or throw.
        (
            "typeError",
            format!("{CERT}.Arithmetic.ThrowsTypeError {call}"),
        )
    } else {
        let answer = if values.is_empty() {
            e.value
        } else {
            format!("(\n        {values}\n        {})", e.value)
        };
        (
            method,
            format!("{HEAP}.{relation} {call} (.prim (.bigint {answer}))"),
        )
    };
    let result = format!(
        "{binders}:\n    {goal} :=\n  {name}_correct.{method} [{inputs}] {refl} (by heap_refl)"
    );
    Some(signature.certificate(source, "Arithmetic", &shape, &result))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lexical_layout_and_bindings_are_part_of_the_claim() {
        let source = "/*hdr*/ export\tfunction cost(x, $y, z,) {\r\n\
            const unit = x * 3n, fee = unit - $y\n\
            let net = -(fee + 1n) // ASI\n\
            return net - -z * x - 1n } ;";
        let cert = propose(source).unwrap();
        let (header, shape) = cert.split_once("] ⟨").unwrap();
        let bytes = header.split_once('[').unwrap().1;
        let decoded = bytes.split(',').map(|n| n.trim().parse::<u8>().unwrap());
        assert!(decoded.eq(source.bytes()));
        let start = source.find("function").unwrap();
        let span = source.find('}').unwrap() + 1 - start;
        assert!(shape.contains(&format!(", {start}, {span}⟩ ts_program «cost»")));
        assert!(shape.contains("⟨\"fee\", false,"));
        assert!(shape.contains("⟨\"net\", true,"));
        assert!(shape.contains("let ts_v4 : Int := (ts_v3 - ts_v1)"));
        assert!(shape.contains("let ts_v5 : Int := (-(ts_v4 + 1))"));
        assert!(shape.contains("((ts_v5 - ((-ts_v2) * ts_v0)) - 1)"));
    }

    #[test]
    fn covers_constants_shadowing_and_abrupt_results() {
        let zero = propose("export function fixed(){return -42n}").unwrap();
        assert!(zero.contains("theorem fixed_result :"));
        assert!(zero.contains("Returns («fixed» []) (.prim (.bigint (-42)))"));
        let shadow = propose("export function Int(Int,ts_v0){throw Int*ts_v0}").unwrap();
        assert!(shadow.contains("theorem ts_u49_6e_74_result (ts_v0 ts_v1 : Int)"));
        assert!(shadow.contains("Throws («ts_u49_6e_74» [.bigint ts_v0, .bigint ts_v1])"));
        for body in ["return x + +x", "throw -(+x)", "const unused=+1n; return x"] {
            let cert = propose(&format!("export function bad(x){{{body}}}")).unwrap();
            assert!(cert.contains("Arithmetic.ThrowsTypeError («bad» [.bigint ts_v0])"));
            assert!(cert.contains("bad_correct.typeError"));
        }
    }

    #[test]
    fn renders_arbitrary_precision_integers_without_rounding() {
        for (raw, expected) in [
            ("0n", "0"),
            ("1_2n", "12"),
            ("4_294_967_296n", "4294967296"),
            ("0Xff_FFn", "0xffFF"),
            ("0x00Fn", "0x00F"),
            ("0B11_0n", "0b110"),
            ("0o0_7n", "0o07"),
        ] {
            let proof = propose(&format!("export function f(){{return {raw}}}")).unwrap();
            assert!(proof.contains(&format!("(.literal {expected})")));
            assert!(proof.contains(&format!("(.bigint {expected})")));
        }
        for token in [
            "0_0n", "00n", "00_1n", "0xn", "0O8n", "0b2n", "3_n", "0x_dn", "1__2n", "0b1__0n",
            "0o3_n", "1N", "0XFnN", "12nn",
        ] {
            assert!(propose(&format!("export function f(){{return {token}}}")).is_none());
        }
        let max = "f".repeat(MAX_LITERAL_DIGITS);
        assert!(numeral(&format!("0x{max}n")).is_some());
        assert!(numeral(&format!("0x{max}0n")).is_none());
    }

    #[test]
    fn rejects_scope_errors_lexical_ambiguities_and_trailing_programs() {
        for body in [
            "return\nx",
            "return/*\r*/x",
            "throw//break\nx",
            "returnx",
            "return x--y",
            "return ++x",
            "return x ** y",
            "return 1",
            "return 01n",
            "return 1n2n",
            "return 1__2n",
            "return 2n/1n",
            "return (x+y",
            "return x, y",
            "return x; y",
            "return missing",
            "const x=3n; return x",
            "let z=z; return z",
            "const z=w; let w=x; return z",
            "let z=x; const z=y; return z",
            "let z=x return z",
            "let z=x; z=y; return z",
            "return x /*",
        ] {
            let source = format!("export function f(x,y){{{body}}}");
            assert!(propose(&source).is_none(), "{source}");
        }
        for source in [
            "export function f(x,x){return x}",
            "export function f(arguments){return arguments}",
            "export function f(α){return α}",
            "export function f(x){return x} export function g(y){return y}",
            "exportfunction f(x){return x}",
            "export function f(x){return x} /*",
            "export function f(x){return x} theorem injected",
        ] {
            assert!(propose(source).is_none(), "{source}");
        }
    }

    #[test]
    fn bounds_only_the_witness_generation_cost() {
        let expression = |e: &str| propose(&format!("export function f(x){{return {e}}}"));
        let nest = |n| format!("{}x{}", "(".repeat(n), ")".repeat(n));
        assert!(expression(&nest(MAX_NESTING)).is_some());
        assert!(expression(&nest(MAX_NESTING + 1)).is_none());
        let names = |n| (0..n).map(|i| format!("x{i}")).collect::<Vec<_>>();
        let params = |n| {
            propose(&format!(
                "export function f({}){{return x0}}",
                names(n).join(",")
            ))
        };
        assert!(params(MAX_PARAMETERS).is_some());
        assert!(params(MAX_PARAMETERS + 1).is_none());
        let locals = |n| {
            let init = names(n).join("=1n,");
            propose(&format!("export function f(){{const {init}=1n;return x0}}"))
        };
        assert!(locals(MAX_LOCALS).is_some());
        assert!(locals(MAX_LOCALS + 1).is_none());
        let chain = |n| "x+".repeat(n) + "x";
        assert!(expression(&chain((MAX_NODES - 1) / 2)).is_some());
        assert!(expression(&chain(MAX_NODES / 2)).is_none());
        let base = "export function f(){ return 0n }";
        let full = base.to_string() + &" ".repeat(MAX_BYTES - base.len());
        assert!(propose(&full).is_some());
        assert!(propose(&(full + " ")).is_none());
    }
}
