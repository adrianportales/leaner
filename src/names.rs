use std::collections::HashSet;
use std::fmt::Write;

// Lean's quoted identifiers can still shadow builtins and structure declarations.
const RESERVED: &[&str] = &[
    "Int",
    "Bool",
    "List",
    "String",
    "Nat",
    "Repr",
    "DecidableEq",
    "decide",
    "true",
    "false",
    "mk",
    "rec",
    "recOn",
    "casesOn",
    "noConfusion",
    "noConfusionType",
    "below",
    "brecOn",
    "binductionOn",
    "ctorIdx",
    "sizeOf_spec",
    "toCtorIdx",
    "injEq",
];

/// Keep the ts_ prefix private. Encoding complete scalar values is injective.
pub fn safe_name(text: &str) -> String {
    if text.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
        && text.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        && !text.starts_with("ts_")
        && !RESERVED.contains(&text)
    {
        return text.to_owned();
    }
    let mut name = String::from("ts_u");
    for (index, ch) in text.chars().enumerate() {
        if index > 0 {
            name.push('_');
        }
        write!(name, "{:x}", ch as u32).unwrap();
    }
    name
}

#[derive(Default)]
pub struct LocalNames {
    index: usize,
    used: HashSet<String>,
}

impl LocalNames {
    pub fn allocate(&mut self, source: &str, globals: &HashSet<String>) -> String {
        let base = safe_name(source);
        if globals.contains(&base) || !self.used.insert(base.clone()) {
            self.index += 1;
            return format!("ts_v{}_{base}", self.index);
        }
        base
    }

    pub fn join(&mut self) -> String {
        self.index += 1;
        format!("ts_join{}", self.index)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keeps_quoted_keywords_but_encodes_reserved_and_non_ascii_names() {
        assert_eq!(safe_name("match"), "match");
        assert_eq!(safe_name("Int"), "ts_u49_6e_74");
        assert_eq!(safe_name("𝒶$"), "ts_u1d4b6_24");
        assert_ne!(safe_name("ts_u49_6e_74"), safe_name("Int"));
    }

    #[test]
    fn shadowing_and_joins_share_a_counter_per_function() {
        let globals = HashSet::from([String::from("x")]);
        let mut names = LocalNames::default();
        assert_eq!(names.allocate("x", &globals), "ts_v1_x");
        assert_eq!(names.allocate("y", &globals), "y");
        assert_eq!(names.join(), "ts_join2");
        assert_eq!(names.allocate("y", &globals), "ts_v3_y");
        assert_ne!(names.allocate("ts_join2", &globals), "ts_join2");
    }
}
