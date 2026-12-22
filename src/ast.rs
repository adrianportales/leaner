//! A read-only view of the TypeScript syntax tree. Flat node indices avoid
//! recursive JSON decoding, and symbols distinguish bindings with equal names.
use crate::{Rejection, Result};
use serde::Deserialize;
use std::collections::HashMap;

#[derive(Debug, Deserialize)]
#[serde(untagged)]
enum Child {
    One(usize),
    Many(Vec<usize>),
}

#[derive(Debug, Default, Deserialize)]
#[serde(default)]
pub(crate) struct EvalContext {
    pub strict_caller: bool,
    pub new_target: bool,
    pub super_property: bool,
    pub super_call: bool,
    pub arguments: bool,
    pub private_names: Vec<String>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(default)]
pub(crate) struct Syntax {
    kind: String,
    start: usize,
    end: usize,
    source_start: Option<usize>,
    fragment_split: usize,
    eval_context: Option<Box<EvalContext>>,
    pub depth: usize,
    children: HashMap<String, Child>,
    text: String,
    units: Vec<u16>,
    raw_units: Vec<u16>,
    cooked_missing: bool,
    prefix: bool,
    optional: bool,
    original: String,
    method: bool,
    static_member: bool,
    shorthand: bool,
    computed: bool,
    generator: bool,
    asynchronous: bool,
    await_loop: bool,
    delegate: bool,
    invalid_unicode: bool,
    non_decimal: bool,
    declaration: String,
    operator: String,
    symbol: Option<u32>,
    library: Option<String>,
    constant: Option<f64>,
}

// The JavaScript adapter allocates a fresh forward index for each child.
// Check the complete tree shape before any infallible node lookups.
pub(crate) fn module_tree(nodes: &[Syntax]) -> bool {
    let Some(root) = nodes.first() else {
        return false;
    };
    if root.kind != "Program"
        || root.depth != 0
        || !matches!(root.children.get("body"), Some(Child::Many(_)))
    {
        return false;
    }
    let mut seen = vec![false; nodes.len()];
    seen[0] = true;
    for (index, parent) in nodes.iter().enumerate() {
        if !seen[index] || parent.kind.is_empty() {
            return false;
        }
        for child in parent.children.values() {
            let ids = match child {
                Child::One(i) => std::slice::from_ref(i),
                Child::Many(items) => items.as_slice(),
            };
            for &id in ids {
                if id <= index
                    || id >= nodes.len()
                    || seen[id]
                    || nodes[id].depth != parent.depth + 1
                {
                    return false;
                }
                seen[id] = true;
            }
        }
    }
    true
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Node<'a> {
    tree: &'a [Syntax],
    data: &'a Syntax,
}

impl<'a> Node<'a> {
    pub fn root(tree: &'a [Syntax]) -> Self {
        Self {
            tree,
            data: &tree[0],
        }
    }

    /// Scan the flat syntax inventory without depending on hash map order.
    pub fn all(self) -> impl Iterator<Item = Self> {
        self.tree.iter().map(move |data| Self {
            tree: self.tree,
            data,
        })
    }

    fn at(self, index: usize) -> Self {
        Self {
            tree: self.tree,
            data: &self.tree[index],
        }
    }

    pub fn child(self, key: &str) -> Option<Self> {
        match self.data.children.get(key)? {
            Child::One(i) => Some(self.at(*i)),
            Child::Many(_) => None,
        }
    }

    // Only for mandatory children on a syntax-checked node of a known kind.
    pub fn get(self, key: &str) -> Self {
        self.child(key).expect("required TypeScript child")
    }

    pub fn has(self, key: &str) -> bool {
        self.data.children.contains_key(key)
    }

    pub fn list(self, key: &str) -> Vec<Self> {
        match self.data.children.get(key) {
            Some(Child::Many(ids)) => ids.iter().map(|i| self.at(*i)).collect(),
            _ => vec![],
        }
    }

    /// Traverse all children, independent of the adapter-specific key names.
    pub fn children(self) -> impl Iterator<Item = Self> {
        self.data.children.values().flat_map(move |c| {
            let ids = match c {
                Child::One(i) => std::slice::from_ref(i),
                Child::Many(ids) => ids.as_slice(),
            };
            ids.iter().map(move |&i| self.at(i))
        })
    }

    pub fn kind(self) -> &'a str {
        &self.data.kind
    }

    pub fn text(self) -> &'a str {
        &self.data.text
    }

    pub fn prefix(self) -> bool {
        self.data.prefix
    }

    pub fn optional(self) -> bool {
        self.data.optional
    }

    /// The scalar adapter marks several unsupported forms with synthetic
    /// kinds. Keep the underlying ESTree shape for the reference compiler.
    pub fn js_kind(self) -> &'a str {
        match self.data.original.as_str() {
            "" => self.kind(),
            kind => kind,
        }
    }

    pub fn method(self) -> bool {
        self.data.method
    }
    pub fn is_static(self) -> bool {
        self.data.static_member
    }
    pub fn shorthand(self) -> bool {
        self.data.shorthand
    }
    pub fn computed(self) -> bool {
        self.data.computed
    }
    pub fn generator(self) -> bool {
        self.data.generator
    }
    pub fn asynchronous(self) -> bool {
        self.data.asynchronous
    }
    pub fn await_loop(self) -> bool {
        self.data.await_loop
    }
    pub fn delegate(self) -> bool {
        self.data.delegate
    }

    pub fn units(self) -> &'a [u16] {
        &self.data.units
    }

    pub fn fragment_split(self) -> usize {
        self.data.fragment_split
    }

    pub fn eval_context(self) -> Option<&'a EvalContext> {
        self.data.eval_context.as_deref()
    }

    pub fn template_part(self) -> (Option<&'a [u16]>, &'a [u16]) {
        (
            (!self.data.cooked_missing).then(|| self.units()),
            &self.data.raw_units,
        )
    }

    pub fn span(self) -> (usize, usize) {
        let start = self.data.source_start.unwrap_or(self.data.start);
        (start, self.data.end.saturating_sub(start))
    }

    pub fn non_decimal(self) -> bool {
        self.data.non_decimal
    }

    pub fn invalid_unicode(self) -> bool {
        self.data.invalid_unicode
    }

    pub fn depth(self) -> usize {
        self.data.depth
    }

    pub fn operator(self) -> &'a str {
        &self.data.operator
    }

    pub fn declaration_kind(self) -> &'a str {
        &self.data.declaration
    }

    pub fn symbol(self) -> Result<u32> {
        self.data
            .symbol
            .ok_or_else(|| self.unsupported("Unresolved identifier."))
    }

    pub fn library(self) -> Option<&'a str> {
        self.data.library.as_deref()
    }

    pub fn constant(self) -> Option<f64> {
        self.data.constant
    }

    pub fn identifier(self) -> Result<&'a str> {
        if self.kind() != "Identifier" || self.invalid_unicode() {
            return Err(self.unsupported("Expected a simple identifier."));
        }
        Ok(self.text())
    }

    pub fn modifiers(self, allowed: &[&str]) -> Result<()> {
        for modifier in self.list("modifiers") {
            if !allowed.contains(&modifier.kind()) {
                return Err(
                    modifier.unsupported(format!("Unsupported modifier: {}.", modifier.text()))
                );
            }
        }
        Ok(())
    }

    pub fn reject(self, code: &str, message: impl Into<String>) -> Rejection {
        Rejection {
            code: code.into(),
            message: message.into(),
            offset: self.data.start,
        }
    }

    pub fn unsupported(self, message: impl Into<String>) -> Rejection {
        self.reject("L100", message)
    }

    pub fn unexpected(self) -> Rejection {
        self.unsupported(format!(
            "Unsupported TypeScript construct: {}.",
            self.kind()
        ))
    }

    pub fn limit(self) -> Rejection {
        self.reject("L003", "Program nesting exceeds the compiler limit.")
    }
}
