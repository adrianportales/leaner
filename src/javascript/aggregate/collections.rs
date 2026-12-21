//! Set and Map with primitive entries. No operation may export an iterator
//! or expose the list used to store a collection. Spread and Array.from
//! consume a fresh iterator before evaluating the next argument.
use super::{Aggregate, Node, Result, Scope, UNDEFINED, unsupported, vectors};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Kind {
    Set,
    Map,
}

impl Kind {
    pub(super) fn op(self) -> &'static str {
        match self {
            Self::Set => "set",
            Self::Map => "map",
        }
    }

    pub(super) fn ctor(self) -> &'static str {
        match self {
            Self::Set => "Set",
            Self::Map => "Map",
        }
    }
}

pub(super) fn algebra(e: Node<'_>) -> Option<(Node<'_>, &str)> {
    vectors::method(e).filter(|(_, name)| {
        matches!(
            *name,
            "union" | "intersection" | "difference" | "symmetricDifference"
        )
    })
}

fn insertion(e: Node) -> Option<(Node, Kind)> {
    let (obj, op) = vectors::method(e)?;
    Some((
        obj,
        match op {
            "add" => Kind::Set,
            "set" => Kind::Map,
            _ => return None,
        },
    ))
}

fn slot(s: &str) -> String {
    format!("(.stored \"{s}\")")
}

// No collection reference escapes to an unknown call. A method anywhere
// in the loop body, including in an inline callback, could nevertheless
// invalidate an eager snapshot of a live iterator.
pub(super) fn may_mutate(e: Node) -> bool {
    matches!(
        vectors::method(e),
        Some((_, "delete" | "clear" | "add" | "set"))
    ) || e.children().any(may_mutate)
}

impl Scope<'_> {
    pub(super) fn collection_result(&self, e: Node) -> Option<Kind> {
        if algebra(e).is_some() {
            return Some(Kind::Set);
        }
        match e.kind() {
            "NewExpression" if e.get("callee").kind() == "Identifier" => {
                match e.get("callee").text() {
                    "Set" => Some(Kind::Set),
                    "Map" => Some(Kind::Map),
                    _ => None,
                }
            }
            "Identifier" => self.aggregate(e.text())?.internal.as_ref()?.collection,
            _ => insertion(e).map(|(_, kind)| kind),
        }
    }

    // Chained add and set return the same receiver. Never allocate a new
    // collection or copy any fields for these calls.
    pub(super) fn insertion_result<'b>(
        &'b self,
        e: Node<'b>,
        steps: &mut Vec<String>,
    ) -> Result<Option<Aggregate<'b>>> {
        let Some((obj, expected)) = insertion(e) else {
            return Ok(None);
        };
        let Some(a) = self.data(obj, steps)? else {
            return Err(unsupported(obj));
        };
        let internal = a.internal.as_ref().ok_or_else(|| unsupported(obj))?;
        if internal.collection != Some(expected) {
            return Err(unsupported(obj));
        }
        let dest = slot(&internal.slot);
        let args = self.vector_args(&e.list("arguments"), steps)?;
        steps.push(format!(
            "(.makeCollection {dest} (.insert .{} {dest} {args}))",
            expected.op()
        ));
        Ok(Some(a.into_owned()))
    }

    fn collection_ref(&self, e: Node, steps: &mut Vec<String>) -> Result<(Kind, String)> {
        let kind = self.collection_result(e).ok_or_else(|| unsupported(e))?;
        let data = self.data(e, steps)?.ok_or_else(|| unsupported(e))?;
        let internal = data.internal.as_ref().ok_or_else(|| unsupported(e))?;
        if internal.collection != Some(kind) {
            return Err(unsupported(e));
        }
        Ok((kind, slot(&internal.slot)))
    }

    pub(super) fn collection_build(
        &self,
        kind: Kind,
        init: Node,
        dest: &str,
        steps: &mut Vec<String>,
    ) -> Result<()> {
        let args = init.list("arguments");
        let dest = slot(dest);
        let builder = if let Some((obj, op)) = algebra(init) {
            let (Kind::Set, left) = self.collection_ref(obj, steps)? else {
                return Err(unsupported(obj));
            };
            let [right] = args.as_slice() else {
                return Err(unsupported(init));
            };
            let (other, right) = self.collection_ref(*right, steps)?;
            format!("(.algebra .{op} {left} .{} {right})", other.op())
        } else {
            if !self.intrinsic(kind.ctor()) {
                return Err(unsupported(init));
            }
            let Some((first, extras)) = args.split_first() else {
                steps.push(format!("(.makeArray {dest} (.literal []))"));
                return Ok(());
            };
            // Evaluate all argument expressions *before* iterating the input
            // and before getting the keys and values of each Map entry.
            let source = if kind == Kind::Map && first.kind() == "ArrayExpression" {
                let mut pairs = Vec::new();
                for row in first.list("elements") {
                    let a = self.data(row, steps)?.ok_or_else(|| unsupported(row))?;
                    if !a.array {
                        return Err(unsupported(row));
                    }
                    pairs.push(a.reference());
                }
                format!("(.fromPairs [{}])", pairs.join(", "))
            } else if self.collection_result(*first).is_some() {
                let (source, data) = self.collection_ref(*first, steps)?;
                if kind != source {
                    return Err(unsupported(*first));
                }
                format!("(.fromList .{} {data})", kind.op())
            } else if kind == Kind::Set
                && extras.is_empty()
                && let Some(view) = self.consume_collection(*first, steps)?
            {
                format!("(.fromList .set {view})")
            } else if let Some(a) = self.data(*first, steps)? {
                if !a.array || kind != Kind::Set {
                    return Err(unsupported(*first));
                }
                format!("(.fromList .set {})", a.reference())
            } else {
                let value = self.expr(*first, steps)?;
                let name = self.save_slot(steps, value);
                format!("(.fromValue .{} \"{name}\")", kind.op())
            };
            self.vector_args(extras, steps)?;
            source
        };
        steps.push(format!("(.makeCollection {dest} {builder})"));
        Ok(())
    }

    pub(super) fn collection_call(
        &self,
        e: Node,
        name: &str,
        args: &[Node],
        steps: &mut Vec<String>,
    ) -> Result<String> {
        let (kind, data) = self.collection_ref(e, steps)?;
        if kind == Kind::Set && matches!(name, "isSubsetOf" | "isSupersetOf" | "isDisjointFrom") {
            let [arg] = args else {
                return Err(unsupported(e));
            };
            let (other, right) = self.collection_ref(*arg, steps)?;
            return Ok(format!(
                "(.collection (.relation .{name} {data} .{} {right}))",
                other.op()
            ));
        }
        let vs = self.vector_args(args, steps)?;
        let op = kind.op();
        Ok(match name {
            "get" if kind == Kind::Map => format!("(.collection (.lookup {data} {vs}))"),
            "has" => format!("(.collection (.member .{op} {data} {vs}))"),
            "delete" => {
                let result = self.save(steps, format!("(.collection (.member .{op} {data} {vs}))"));
                steps.push(format!(
                    "(.makeCollection {data} (.erase .{op} {data} {vs}))"
                ));
                result
            }
            "clear" => {
                steps.push(format!("(.makeArray {data} (.literal []))"));
                UNDEFINED.into()
            }
            _ => return Err(unsupported(e)),
        })
    }

    pub(super) fn consume_collection(
        &self,
        e: Node,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        let (obj, keys) = if self.collection_result(e) == Some(Kind::Set) {
            (e, true)
        } else if let Some((obj, name @ ("keys" | "values"))) = vectors::method(e)
            && self.collection_result(obj).is_some()
        {
            (obj, name == "keys")
        } else {
            return Ok(None);
        };
        let (kind, data) = self.collection_ref(obj, steps)?;
        if matches!(vectors::method(e), Some((_, "keys" | "values"))) {
            self.vector_args(&e.list("arguments"), steps)?;
        }
        let result = self.new_vector(steps).reference();
        steps.push(format!(
            "(.makeCollection {result} (.view .{} {data} {keys}))",
            kind.op()
        ));
        Ok(Some(result))
    }
}
