//! Compile the regular fragment of an ECMAScript literal for a single
//! Boolean test. Work directly on UTF-16 so a quantifier after an astral
//! character applies to its second code unit in non-Unicode mode.
//!
//! Bound parsing depth, the emitted program and expansion work separately.
//! Even nested counted repetitions of empty groups must terminate promptly.

const MAX_UNITS: usize = 4096;
const MAX_DEPTH: usize = 64;
const MAX_CODE: usize = 512;
const MAX_WORK: usize = 2048;

enum Item {
    Unit(u16),
    Range(u16, u16),
    Set(&'static str, bool),
}

impl Item {
    fn render(&self) -> String {
        match self {
            Self::Unit(c) => format!("(.unit {c})"),
            Self::Range(a, b) => format!("(.range {a} {b})"),
            Self::Set(name, flag) => format!("(.{name} {flag})"),
        }
    }
}

enum Expr {
    Check(&'static str, bool),
    Consume(bool, Vec<Item>),
    Seq(Vec<Self>),
    Alt(Vec<Self>),
    Repeat(Box<Self>, usize, Option<usize>),
}

struct Parser<'a> {
    input: &'a [u16],
    multiline: bool,
    dot_all: bool,
}

impl Parser<'_> {
    // Only syntax uses ASCII lookahead. Fetch literals with unit() instead
    // of truncating a non-ASCII code unit to its low byte.
    fn peek(&self) -> Option<u8> {
        u8::try_from(*self.input.first()?).ok()
    }

    fn eat(&mut self, c: u8) -> bool {
        if self.peek() == Some(c) {
            self.input = &self.input[1..];
            true
        } else {
            false
        }
    }

    fn unit(&mut self) -> Option<u16> {
        let (&c, rest) = self.input.split_first()?;
        self.input = rest;
        Some(c)
    }

    fn hex(&mut self, digits: usize) -> Option<u16> {
        let mut n = 0;
        for _ in 0..digits {
            let d = char::from(u8::try_from(self.unit()?).ok()?).to_digit(16)?;
            n = n * 16 + d as u16;
        }
        Some(n)
    }

    fn escape(&mut self) -> Option<Item> {
        let c = u8::try_from(self.unit()?).ok()?;
        Some(match c {
            b'd' | b'D' => Item::Set("digits", c == b'D'),
            b's' | b'S' => Item::Set("spaces", c == b'S'),
            b'w' | b'W' => Item::Set("words", c == b'W'),
            // Outside a class, term() has already consumed word boundaries.
            b'b' => Item::Unit(8),
            b't' => Item::Unit(9),
            b'n' => Item::Unit(10),
            b'v' => Item::Unit(11),
            b'f' => Item::Unit(12),
            b'r' => Item::Unit(13),
            b'0' if !self.peek().is_some_and(|d| d.is_ascii_digit()) => Item::Unit(0),
            b'x' => Item::Unit(self.hex(2)?),
            b'u' => Item::Unit(self.hex(4)?),
            b'c' => {
                let control = u8::try_from(self.unit()?).ok()?;
                if !control.is_ascii_alphabetic() {
                    return None;
                }
                Item::Unit(u16::from(control % 32))
            }
            _ if c.is_ascii_punctuation() || c == b' ' => Item::Unit(u16::from(c)),
            // No decimal backreferences, legacy octal, named references,
            // property escapes, or ambiguous legacy identity escapes.
            _ => return None,
        })
    }

    fn class_item(&mut self) -> Option<Item> {
        if self.eat(b'\\') {
            self.escape()
        } else {
            Some(Item::Unit(self.unit()?))
        }
    }

    fn class(&mut self) -> Option<Expr> {
        let neg = self.eat(b'^');
        let mut items = Vec::new();
        while !self.eat(b']') {
            let left = self.class_item()?;
            if self.peek() == Some(b'-') && self.input.get(1) != Some(&u16::from(b']')) {
                self.unit()?;
                // Exclude Annex B ranges with a set-valued endpoint.
                let (Item::Unit(a), Item::Unit(b)) = (left, self.class_item()?) else {
                    return None;
                };
                if a > b {
                    return None;
                }
                items.push(Item::Range(a, b));
            } else {
                items.push(left);
            }
        }
        Some(Expr::Consume(neg, items))
    }

    fn count(&mut self) -> Option<usize> {
        let mut n = 0;
        let mut any = false;
        while let Some(c @ b'0'..=b'9') = self.peek() {
            self.unit()?;
            any = true;
            n = 10 * n + usize::from(c - b'0');
            if n > MAX_CODE {
                return None;
            }
        }
        any.then_some(n)
    }

    fn quantified(&mut self, atom: Expr) -> Option<Expr> {
        let (lo, hi) = if self.eat(b'*') {
            (0, None)
        } else if self.eat(b'+') {
            (1, None)
        } else if self.eat(b'?') {
            (0, Some(1))
        } else if self.eat(b'{') {
            let min = self.count()?;
            let max = if !self.eat(b',') {
                Some(min)
            } else if self.peek() == Some(b'}') {
                None
            } else {
                Some(self.count()?)
            };
            if !self.eat(b'}') || max.is_some_and(|n| n < min) {
                return None;
            }
            (min, max)
        } else {
            return Some(atom);
        };
        // Lazy and greedy forms differ only in preference among successes.
        self.eat(b'?');
        Some(Expr::Repeat(Box::new(atom), lo, hi))
    }

    fn term(&mut self, depth: usize) -> Option<Expr> {
        if self.eat(b'^') {
            return Some(Expr::Check("start", self.multiline));
        }
        if self.eat(b'$') {
            return Some(Expr::Check("finish", self.multiline));
        }
        let atom = if self.eat(b'(') {
            if depth >= MAX_DEPTH || (self.eat(b'?') && !self.eat(b':')) {
                return None;
            }
            let inner = self.disjunction(depth + 1)?;
            if !self.eat(b')') {
                return None;
            }
            inner
        } else if self.eat(b'[') {
            self.class()?
        } else if self.eat(b'.') {
            Expr::Consume(false, vec![Item::Set("dot", self.dot_all)])
        } else if self.eat(b'\\') {
            if self.eat(b'b') {
                return Some(Expr::Check("boundary", false));
            }
            if self.eat(b'B') {
                return Some(Expr::Check("boundary", true));
            }
            Expr::Consume(false, vec![self.escape()?])
        } else {
            if matches!(
                self.peek(),
                Some(b'*' | b'+' | b'?' | b'{' | b'}' | b']' | b'/')
            ) {
                return None;
            }
            Expr::Consume(false, vec![Item::Unit(self.unit()?)])
        };
        self.quantified(atom)
    }

    fn disjunction(&mut self, depth: usize) -> Option<Expr> {
        let mut arms = Vec::new();
        loop {
            let mut terms = Vec::new();
            while !self.input.is_empty() && !matches!(self.peek(), Some(b'|' | b')')) {
                terms.push(self.term(depth)?);
            }
            arms.push(Expr::Seq(terms));
            if !self.eat(b'|') {
                return Some(Expr::Alt(arms));
            }
        }
    }
}

struct Program {
    code: Vec<String>,
    remaining: usize,
}

impl Program {
    fn push(&mut self, instruction: String) -> Option<usize> {
        let pc = self.code.len();
        if pc >= MAX_CODE {
            return None;
        }
        self.code.push(instruction);
        Some(pc)
    }

    // Build backwards, threading a common success continuation through
    // alternatives. A repetition with no upper bound needs one loop edge.
    fn emit(&mut self, expr: &Expr, next: usize) -> Option<usize> {
        self.remaining = self.remaining.checked_sub(1)?;
        match expr {
            Expr::Check(kind, flag) => self.push(format!("(.check (.{kind} {flag}) {next})")),
            Expr::Consume(neg, items) => {
                self.remaining = self.remaining.checked_sub(items.len())?;
                if !neg && let [Item::Unit(c)] = items.as_slice() {
                    return self.push(format!("(.literal {c} {next})"));
                }
                let items = items
                    .iter()
                    .map(Item::render)
                    .collect::<Vec<_>>()
                    .join(", ");
                self.push(format!("(.consume {neg} [{items}] {next})"))
            }
            Expr::Seq(terms) => terms.iter().rev().try_fold(next, |pc, t| self.emit(t, pc)),
            Expr::Alt(arms) => {
                let (first, rest) = arms.split_first()?;
                let mut pc = self.emit(first, next)?;
                for arm in rest {
                    let right = self.emit(arm, next)?;
                    pc = self.push(format!("(.split {pc} {right})"))?;
                }
                Some(pc)
            }
            Expr::Repeat(body, min, max) => {
                let mut pc = next;
                let mut required = *min;
                if let Some(upper) = max {
                    for _ in *min..*upper {
                        let branch = self.emit(body, pc)?;
                        pc = self.push(format!("(.split {branch} {pc})"))?;
                    }
                } else {
                    let join = self.push(String::new())?;
                    let branch = self.emit(body, join)?;
                    self.code[join] = format!("(.split {branch} {next})");
                    pc = if required == 0 {
                        join
                    } else {
                        required -= 1;
                        branch
                    };
                }
                for _ in 0..required {
                    pc = self.emit(body, pc)?;
                }
                Some(pc)
            }
        }
    }
}

/// Fresh literals start at index zero. Neither global search nor capture
/// indices affect this single test. Reject all other unmodeled flags.
pub(super) fn compile(pattern: &[u16], flags: &str) -> Option<String> {
    if pattern.len() > MAX_UNITS
        || pattern
            .iter()
            .any(|c| matches!(*c, 10 | 13 | 0x2028 | 0x2029))
        || flags.bytes().enumerate().any(|(i, c)| {
            !matches!(c, b'd' | b'g' | b'm' | b's') || flags.as_bytes()[..i].contains(&c)
        })
    {
        return None;
    }
    let mut parser = Parser {
        input: pattern,
        multiline: flags.contains('m'),
        dot_all: flags.contains('s'),
    };
    let expr = parser.disjunction(0)?;
    if !parser.input.is_empty() {
        return None;
    }
    let mut program = Program {
        code: vec![".accept".to_owned()],
        remaining: MAX_WORK,
    };
    let start = program.emit(&expr, 0)?;
    let code = program.code.join(", ");
    Some(format!(
        "(_root_.Leaner.Source.Regexp.Pattern.mk {start} #[{code}])"
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lower(source: &str, flags: &str) -> Option<String> {
        compile(&source.encode_utf16().collect::<Vec<_>>(), flags)
    }

    #[test]
    fn syntax_and_flags() {
        for pat in [
            r"^(?:a|bc)+?[x-z\d_-]{2,5}$",
            r"[\b-\t\cZ\S\W]|^\B\w+\b",
            r"\/\.\[\]\(\)\{\}\?\*\+\|\^\$\\",
            r"[^]|[]|[--a]|[-b]|[x-]",
            r"(|x?)*|(?:){0}|(a{2,}){03}?",
            r"\xA9\u2028\0\n\r\f\v\cA",
            r"[\uD800-\uDFFF]",
        ] {
            assert!(lower(pat, "sgdm").is_some(), "{pat}");
        }
        assert_eq!(lower("x+?", "gd"), lower("x+", ""));
        assert_eq!(lower("x", ""), lower("(?:x)", ""));
        assert_eq!(lower("x", ""), lower("(x)", ""));
        assert_ne!(lower("^.$", "m"), lower("^.$", "s"));
        assert_eq!(
            lower("^.$", "ms").unwrap(),
            "(_root_.Leaner.Source.Regexp.Pattern.mk 3 #[.accept, (.check (.finish true) 0), (.consume false [(.dot true)] 1), (.check (.start true) 2)])"
        );
    }

    #[test]
    fn non_unicode_mode_preserves_code_units() {
        assert_eq!(lower("🚀+", ""), lower(r"\uD83D\uDE80+", ""));
        assert_eq!(compile(&[0xd800], ""), lower(r"\ud800", ""));
        // U+012A and U+015C end in the low bytes of '*' and backslash.
        let code = compile(&[0x12a, 0x15c], "").unwrap();
        assert!(code.contains("(.literal 298 "));
        assert!(code.contains("(.literal 348 "));
    }

    #[test]
    fn reject_unsupported_and_malformed_patterns() {
        for flags in ["i", "u", "v", "y", "dd", "sgmgs", "g!", "σ"] {
            assert_eq!(lower("x", flags), None, "{flags}");
        }
        for pat in [
            r"(a)\1",
            r"\k<n>",
            r"(?<n>a)",
            "(?=a)",
            "(?!a)",
            "(?<=a)",
            "(?<!a)",
            "(?i:a)",
            r"\p{L}",
            r"\007",
            r"\8",
            r"\c1",
            r"\u{1F600}",
            r"\xG0",
            r"[\d-z]",
            r"[a-\w]",
            "[z-a]",
            "a{3,1}",
            "a{,4}",
            "a{2",
            "a???",
            "*",
            "^+",
            r"\b*",
            "[a",
            "[a-",
            "[",
            "(",
            ")",
            "a)",
            "\\",
            "/",
            "\n",
            "\u{2028}",
        ] {
            assert_eq!(lower(pat, ""), None, "{pat}");
        }
    }

    #[test]
    fn refuse_expansion_before_large_allocations() {
        let nested = |n: usize| format!("{}a{}", "(".repeat(n), ")".repeat(n));
        assert!(lower(&nested(MAX_DEPTH), "").is_some());
        assert_eq!(lower(&nested(MAX_DEPTH + 1), ""), None);
        assert_eq!(lower(&"a".repeat(MAX_UNITS + 1), ""), None);
        assert_eq!(lower(&format!("a{{{MAX_CODE}}}"), ""), None);
        assert_eq!(lower("a{999999999999999999999999}", ""), None);
        assert_eq!(lower("((a{0}){500}){500}", ""), None);
        assert_eq!(lower("([a-z]{100}){100}", ""), None);
    }
}
