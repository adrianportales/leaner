//! Compile the regular fragment of an ECMAScript literal for a single
//! Boolean test. Work directly on UTF-16 so a quantifier after an astral
//! character applies to its second code unit in non-Unicode mode.
//!
//! Bound parsing depth, the emitted program and expansion work separately.
//! Even nested counted repetitions of empty groups must terminate promptly.

mod case;

const MAX_UNITS: usize = 4096;
const MAX_DEPTH: usize = 64;
const MAX_CODE: usize = 512;
const MAX_WORK: usize = 2048;

enum Item {
    Unit(u32),
    Range(u32, u32),
    Set(&'static str, bool),
}

type Interval = (u32, u32);

fn merge(ranges: &mut Vec<Interval>) {
    ranges.sort_unstable();
    ranges.dedup_by(|(lo, hi), (_, prev)| {
        if *lo <= *prev + 1 {
            *prev = (*prev).max(*hi);
            true
        } else {
            false
        }
    });
}

// Close a set under *equality* of canonicalizations, so e.g. the range
// [A-z] still includes punctuation. Folding just the endpoints is unsound.
fn close_case(ranges: &mut Vec<Interval>, unicode: bool) {
    if ranges.is_empty() {
        return;
    }
    merge(ranges);
    let contains = |c| {
        let i = ranges.partition_point(|&(_, hi)| hi < c);
        ranges.get(i).is_some_and(|&(lo, _)| lo <= c)
    };
    let mut extra = Vec::new();
    let groups = if unicode { case::UNICODE } else { case::LEGACY };
    for &(end, stride, group) in groups {
        if group[0] > ranges.last().unwrap().1 {
            break;
        }
        if group[group.len() - 1] + end < ranges[0].0 {
            continue;
        }
        for n in (0..=end).step_by(stride) {
            if group.iter().any(|&c| contains(c + n)) {
                for &c in group {
                    if !contains(c + n) {
                        extra.push((c + n, c + n));
                    }
                }
            }
        }
    }
    ranges.extend(extra);
    merge(ranges);
}

// In v mode, sets consist of all code points with a given canonical
// representative. The inverse image of a union, complement or intersection
// is the corresponding operation on these closed sets. Operations therefore
// need only sorted, disjoint intervals, even with /iv.
fn complement(ranges: Vec<Interval>) -> Vec<Interval> {
    let mut out = Vec::new();
    let mut next = 0;
    for (lo, hi) in ranges {
        if next < lo {
            out.push((next, lo - 1));
        }
        next = hi + 1;
    }
    if next <= 0x10ffff {
        out.push((next, 0x10ffff));
    }
    out
}

impl Item {
    fn interval((lo, hi): Interval) -> Self {
        if lo == hi {
            Self::Unit(lo)
        } else {
            Self::Range(lo, hi)
        }
    }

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

#[derive(Clone, Copy)]
struct Modifiers {
    ignore_case: bool,
    multiline: bool,
    dot_all: bool,
}

struct Parser<'a> {
    input: &'a [u16],
    unicode: bool,
    sets: bool,
    flags: Modifiers,
}

fn pair(lead: u16, trail: u16) -> u32 {
    0x10000 + u32::from(lead - 0xd800) * 1024 + u32::from(trail - 0xdc00)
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

    fn point(&mut self) -> Option<u32> {
        let lead = self.unit()?;
        if self.unicode
            && (0xd800..0xdc00).contains(&lead)
            && let Some(&trail @ 0xdc00..=0xdfff) = self.input.first()
        {
            self.unit()?;
            return Some(pair(lead, trail));
        }
        Some(u32::from(lead))
    }

    fn hex(&mut self, digits: usize) -> Option<u16> {
        let mut n = 0;
        for _ in 0..digits {
            let d = char::from(u8::try_from(self.unit()?).ok()?).to_digit(16)?;
            n = n * 16 + d as u16;
        }
        Some(n)
    }

    fn unicode_escape(&mut self) -> Option<u32> {
        if self.unicode && self.eat(b'{') {
            let mut n = 0;
            loop {
                let d = char::from(u8::try_from(self.unit()?).ok()?).to_digit(16)?;
                n = n * 16 + d;
                if n > 0x10ffff {
                    return None;
                }
                if self.eat(b'}') {
                    return Some(n);
                }
            }
        }
        let lead = self.hex(4)?;
        // Only consecutive fixed-width escapes form a pair. A braced
        // surrogate or a raw unit next to an escape remains a separate atom.
        if self.unicode && (0xd800..0xdc00).contains(&lead) {
            let rest = self.input;
            if self.eat(b'\\')
                && self.eat(b'u')
                && let Some(trail @ 0xdc00..=0xdfff) = self.hex(4)
            {
                return Some(pair(lead, trail));
            }
            self.input = rest;
        }
        Some(u32::from(lead))
    }

    fn identity_escape(&self, c: u8, class: bool) -> bool {
        if !self.unicode {
            return c.is_ascii_punctuation() || c == b' ';
        }
        br"^$\.*+?()[]{}|/".contains(&c)
            || (class && (c == b'-' || (self.sets && b"&!#%,:;<=>@~`".contains(&c))))
    }

    fn folded_words(&self) -> bool {
        self.unicode && self.flags.ignore_case
    }

    fn consume(&self, neg: bool, mut items: Vec<Item>) -> Expr {
        if self.flags.ignore_case {
            let mut ranges = Vec::new();
            // All nonliteral escapes are already closed in their own mode.
            items.retain(|item| {
                ranges.push(match *item {
                    Item::Unit(c) => (c, c),
                    Item::Range(lo, hi) => (lo, hi),
                    Item::Set(..) => return true,
                });
                false
            });
            close_case(&mut ranges, self.unicode);
            items.extend(ranges.into_iter().map(Item::interval));
        }
        Expr::Consume(neg, items)
    }

    fn escape(&mut self, class: bool) -> Option<Item> {
        let c = u8::try_from(self.unit()?).ok()?;
        Some(match c {
            b'd' | b'D' => Item::Set("digits", c == b'D'),
            b's' | b'S' => Item::Set("spaces", c == b'S'),
            b'w' | b'W' => Item::Set(
                if self.folded_words() {
                    "foldedWords"
                } else {
                    "words"
                },
                c == b'W',
            ),
            // Outside a class, term() has already consumed word boundaries.
            b'b' => Item::Unit(8),
            b't' => Item::Unit(9),
            b'n' => Item::Unit(10),
            b'v' => Item::Unit(11),
            b'f' => Item::Unit(12),
            b'r' => Item::Unit(13),
            b'0' if !self.peek().is_some_and(|d| d.is_ascii_digit()) => Item::Unit(0),
            b'x' => Item::Unit(u32::from(self.hex(2)?)),
            b'u' => Item::Unit(self.unicode_escape()?),
            b'c' => {
                let control = u8::try_from(self.unit()?).ok()?;
                if !control.is_ascii_alphabetic() {
                    return None;
                }
                Item::Unit(u32::from(control % 32))
            }
            _ if self.identity_escape(c, class) => Item::Unit(u32::from(c)),
            // No decimal backreferences, legacy octal, named references,
            // property escapes, or ambiguous legacy identity escapes.
            _ => return None,
        })
    }

    fn class_item(&mut self) -> Option<Item> {
        if self.eat(b'\\') {
            self.escape(true)
        } else {
            if self.sets
                && let Some(c) = self.peek()
                && (b"()[]{}/-|".contains(&c)
                    || (b"&!#$%*+,.:;<=>?@^`~".contains(&c)
                        && self.input.get(1) == Some(&u16::from(c))))
            {
                // Never read set syntax as an unescaped character.
                return None;
            }
            Some(Item::Unit(self.point()?))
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
        Some(self.consume(neg, items))
    }

    fn set_operator(&self) -> Option<u8> {
        let c @ (b'&' | b'-') = self.peek()? else {
            return None;
        };
        (self.input.get(1) == Some(&u16::from(c))).then_some(c)
    }

    // The Boolean result distinguishes bare ranges, permitted in unions
    // but not as direct operands of intersection or subtraction.
    fn set_operand(&mut self, depth: usize) -> Option<(Vec<Interval>, bool)> {
        if self.eat(b'[') {
            return Some((self.set_class(depth + 1)?, false));
        }
        match self.class_item()? {
            Item::Unit(lo) => {
                let range = self.set_operator().is_none() && self.eat(b'-');
                let hi = if range {
                    let Item::Unit(hi) = self.class_item()? else {
                        return None;
                    };
                    if hi < lo {
                        return None;
                    }
                    hi
                } else {
                    lo
                };
                let mut values = vec![(lo, hi)];
                if self.flags.ignore_case {
                    close_case(&mut values, true);
                }
                Some((values, range))
            }
            Item::Set(name, neg) => {
                let mut values = match name {
                    "digits" => vec![(48, 57)],
                    "words" | "foldedWords" => vec![(48, 57), (65, 90), (95, 95), (97, 122)],
                    // WhiteSpace and LineTerminator, as in StringNumeric.isSpace.
                    "spaces" => vec![
                        (9, 13),
                        (0x20, 0x20),
                        (0xa0, 0xa0),
                        (0x1680, 0x1680),
                        (0x2000, 0x200a),
                        (0x2028, 0x2029),
                        (0x202f, 0x202f),
                        (0x205f, 0x205f),
                        (0x3000, 0x3000),
                        (0xfeff, 0xfeff),
                    ],
                    _ => return None,
                };
                if name == "foldedWords" {
                    close_case(&mut values, true);
                }
                Some((if neg { complement(values) } else { values }, false))
            }
            Item::Range(..) => None,
        }
    }

    fn set_class(&mut self, depth: usize) -> Option<Vec<Interval>> {
        if depth >= MAX_DEPTH {
            return None;
        }
        let neg = self.eat(b'^');
        let mut items = Vec::new();
        if !self.eat(b']') {
            let (first, range) = self.set_operand(depth)?;
            if let Some(op) = self.set_operator() {
                if range {
                    return None;
                }
                // A ∩ B ∩ ... = ¬(¬A ∪ ¬B ∪ ...).
                // A − B − ... = ¬(¬A ∪ B ∪ ...).
                items = complement(first);
                while self.set_operator() == Some(op) {
                    self.input = &self.input[2..];
                    if op == b'&' && self.peek() == Some(b'&') {
                        return None;
                    }
                    let (right, range) = self.set_operand(depth)?;
                    if range {
                        return None;
                    }
                    items.extend(if op == b'&' { complement(right) } else { right });
                }
                if !self.eat(b']') {
                    return None;
                }
                merge(&mut items);
                items = complement(items);
            } else {
                items = first;
                while !self.eat(b']') {
                    items.extend(self.set_operand(depth)?.0);
                }
                merge(&mut items);
            }
        }
        Some(if neg { complement(items) } else { items })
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

    // ECMAScript 2025 groups can enable or disable i, m, s locally. The
    // compiler resolves these modes at each assertion or consuming atom.
    fn modifiers(&mut self) -> Option<()> {
        let mut seen = Vec::new();
        let mut enabled = true;
        loop {
            let c = u8::try_from(self.unit()?).ok()?;
            if c == b':' && (enabled || !seen.is_empty()) {
                return Some(());
            }
            if c == b'-' && enabled {
                enabled = false;
                continue;
            }
            if seen.contains(&c) {
                return None;
            }
            seen.push(c);
            match c {
                b'i' => self.flags.ignore_case = enabled,
                b'm' => self.flags.multiline = enabled,
                b's' => self.flags.dot_all = enabled,
                _ => return None,
            }
        }
    }

    fn term(&mut self, depth: usize) -> Option<Expr> {
        if self.eat(b'^') {
            return Some(Expr::Check("start", self.flags.multiline));
        }
        if self.eat(b'$') {
            return Some(Expr::Check("finish", self.flags.multiline));
        }
        let atom = if self.eat(b'(') {
            if depth >= MAX_DEPTH {
                return None;
            }
            let outer = self.flags;
            if self.eat(b'?') {
                self.modifiers()?;
            }
            let inner = self.disjunction(depth + 1)?;
            self.flags = outer;
            if !self.eat(b')') {
                return None;
            }
            inner
        } else if self.eat(b'[') {
            if self.sets {
                let items = self
                    .set_class(depth)?
                    .into_iter()
                    .map(Item::interval)
                    .collect();
                Expr::Consume(false, items)
            } else {
                self.class()?
            }
        } else if self.eat(b'.') {
            Expr::Consume(false, vec![Item::Set("dot", self.flags.dot_all)])
        } else if self.eat(b'\\') {
            if let Some(c @ (b'b' | b'B')) = self.peek() {
                self.unit()?;
                let kind = if self.folded_words() {
                    "foldedBoundary"
                } else {
                    "boundary"
                };
                return Some(Expr::Check(kind, c == b'B'));
            }
            let item = self.escape(false)?;
            self.consume(false, vec![item])
        } else {
            if matches!(
                self.peek(),
                Some(b'*' | b'+' | b'?' | b'{' | b'}' | b']' | b'/')
            ) {
                return None;
            }
            let c = self.point()?;
            self.consume(false, vec![Item::Unit(c)])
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
/// indices affect this single test. Sticky mode requires an absolute
/// start assertion even when multiline anchors are enabled.
pub(super) fn compile(pattern: &[u16], flags: &str) -> Option<String> {
    let sets = flags.contains('v');
    let unicode = flags.contains('u') || sets;
    if (sets && flags.contains('u'))
        || pattern.len() > MAX_UNITS
        || pattern
            .iter()
            .any(|c| matches!(*c, 10 | 13 | 0x2028 | 0x2029))
        || flags
            .bytes()
            .enumerate()
            .any(|(i, c)| !b"dgimsuvy".contains(&c) || flags.as_bytes()[..i].contains(&c))
    {
        return None;
    }
    let mut parser = Parser {
        input: pattern,
        unicode,
        sets,
        flags: Modifiers {
            ignore_case: flags.contains('i'),
            multiline: flags.contains('m'),
            dot_all: flags.contains('s'),
        },
    };
    let expr = parser.disjunction(0)?;
    if !parser.input.is_empty() {
        return None;
    }
    let mut program = Program {
        code: vec![".accept".to_owned()],
        remaining: MAX_WORK,
    };
    let mut start = program.emit(&expr, 0)?;
    if flags.contains('y') {
        start = program.push(format!("(.check (.start false) {start})"))?;
    }
    let code = program.code.join(", ");
    let mode = if unicode { "codePoints" } else { "mk" };
    Some(format!(
        "(_root_.Leaner.Source.Regexp.Pattern.{mode} {start} #[{code}])"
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
    fn unicode_points_and_sticky_start() {
        for flags in ["u", "v", "dgimsuy", "dgimsvy"] {
            let rocket = lower("🚀+", flags).unwrap();
            assert!(rocket.contains("(.literal 128640 "));
            assert_eq!(lower(r"\uD83D\uDE80+", flags), Some(rocket.clone()));
            assert_eq!(lower(r"\u{0001f680}+", flags), Some(rocket.clone()));
            assert_ne!(lower(r"\u{d83d}\u{de80}+", flags), Some(rocket));
            assert_eq!(compile(&[0xd800], flags), lower(r"\ud800", flags));
            assert_eq!(
                lower("[😀-🚀]", flags),
                lower(r"[\u{1f600}-\ud83d\ude80]", flags)
            );
        }
        // Sticky mode cannot restart after a line terminator.
        assert_eq!(lower("x", "myg"), lower("^x", ""));
        assert_ne!(lower("x", "myg"), lower("^x", "m"));
        assert_ne!(lower("x|y", "y"), lower("^x|y", ""));
    }

    #[test]
    fn simple_and_legacy_case_equivalence() {
        assert_eq!(lower("[a-z]", "i"), lower("[A-Za-z]", ""));
        assert_eq!(lower("[a-z]", "iu"), lower("[A-Za-zſK]", "u"));
        assert_eq!(lower("[A-z]", "i"), lower("[A-z]", ""));
        assert_eq!(lower("ß", "i"), lower("ß", ""));
        assert_eq!(lower("ß", "iu"), lower("[ßẞ]", "u"));
        assert_eq!(lower("ς", "i"), lower("Σ", "i"));
        assert_eq!(lower("𐐀", "iu"), lower("𐐨", "iu"));
        assert_ne!(lower("𐐀", "i"), lower("𐐨", "i"));
        assert_eq!(lower("(?i:ab)z", ""), lower("[Aa][Bb]z", ""));
        assert_eq!(lower("(?i:(?-i:ab)z)", ""), lower("ab[Zz]", ""));
        assert_eq!(lower("(?s-m:^.$)", "m"), lower("^.$", "s"));
        let word = lower(r"\b\W(?-i:\B\w)", "iu").unwrap();
        for item in [
            "foldedBoundary false",
            "foldedWords true",
            "boundary true",
            "words false",
        ] {
            assert!(word.contains(item), "{item}");
        }
    }

    #[test]
    fn every_mapped_literal_expands_to_its_entire_group() {
        for (unicode, spans) in [(false, case::LEGACY), (true, case::UNICODE)] {
            for &(end, stride, group) in spans {
                for n in (0..=end).step_by(stride) {
                    let expected = group.iter().map(|&c| c + n).collect::<Vec<_>>();
                    for &c in &expected {
                        let mut ranges = vec![(c, c)];
                        close_case(&mut ranges, unicode);
                        let expanded = ranges.into_iter().flat_map(|(a, b)| a..=b);
                        assert_eq!(expanded.collect::<Vec<_>>(), expected);
                    }
                }
            }
        }
    }

    #[test]
    fn unicode_set_algebra_folds_before_negating() {
        // ECMA-262 §22.2.2.9 folds each ClassSetOperand, including a
        // bare character to the left of the operator. See regexp.mjs
        // for a difference with Node 22.16.0 on these two spellings.
        assert_eq!(lower("[a--x]", "iv"), lower("[[a]--x]", "iv"));
        assert_eq!(lower("[a&&A]", "iv"), lower("[[a]&&A]", "iv"));
        assert_eq!(lower("[[a-z]&&[k]]", "iv"), lower("[KkK]", "v"));
        assert_eq!(lower("[[a-z]--[A-Z]]", "iv"), lower("[]", "v"));
        assert_eq!(lower("[[a-z]--[k]]", "iv"), lower("[[a-z]&&[^k]]", "iv"));
        assert_eq!(lower(r"[\w&&\W]", "iv"), lower("[]", "v"));
        assert_eq!(lower(r"[\w--[A-Z]--\d]", "iv"), lower("_", "v"));
        assert_eq!(lower(r"[\s\D\d]", "v"), lower("[^]", "v"));
        assert_eq!(lower(r"[[\D]&&[^\S]]", "v"), lower(r"[\s]", "v"));
        assert_eq!(lower(r"[\-\&]", "v"), lower(r"[&\-]", "v"));
        assert_eq!(lower("[[a-c]d[eg]]", "v"), lower("[a-eg]", "v"));
    }

    #[test]
    fn malformed_unicode_and_unsupported_properties() {
        for flags in ["u", "v"] {
            for pat in [
                r"\u{}",
                r"\u{110000}",
                r"\u{000fffffff}",
                r"\u{1z}",
                r"\u{12",
                r"\p{Letter}",
                r"\P{Script=Greek}",
                r"\-",
                r"\!",
                r"\ ",
            ] {
                assert_eq!(lower(pat, flags), None, "{pat}/{flags}");
            }
        }
        for pat in [
            r"[\q{ab|c}]",
            "[a--b&&c]",
            "[a&&&b]",
            "[a-z&&b]",
            "[a--b-z]",
            "[ab&&b]",
            "[ab--a]",
            "[a--bc]",
            "[a--]",
            "[a-]",
            "[()]",
            "[!!]",
            "[[]",
        ] {
            assert_eq!(lower(pat, "v"), None, "{pat}/v");
        }
        assert!(lower("[a&&b]", "u").is_some());
        assert!(lower(r"[\-]", "u").is_some());
    }

    #[test]
    fn reject_unsupported_and_malformed_patterns() {
        for flags in ["uv", "vu", "ii", "yy", "dd", "sgmgs", "g!", "σ"] {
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
            "(?i-i:a)",
            "(?mm:a)",
            "(?-:a)",
            "(?u:a)",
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
        let deep = format!(
            "{}a{}",
            "[".repeat(MAX_DEPTH + 1),
            "]".repeat(MAX_DEPTH + 1)
        );
        assert_eq!(lower(&deep, "v"), None);
        assert_eq!(lower(r"[\s\w]{400}", "iv"), None);
    }
}
