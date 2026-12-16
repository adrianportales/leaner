//! Resolve type aliases and preserve the identity of named records.

use std::collections::HashMap;

use crate::ast::Node;
use crate::ir::{NumberMode, Record, Type};
use crate::names::safe_name;
use crate::{MAX_DEPTH, Result};

pub(crate) fn expect(node: Node<'_>, actual: &Type, expected: Option<&Type>) -> Result<()> {
    if let Some(expected) = expected
        && actual != expected
    {
        return Err(node.reject(
            "L201",
            format!("Expected {expected}, got {actual}. Implicit conversions and structural subtyping are unsupported."),
        ));
    }
    Ok(())
}

// Inferred values and resolved aliases can carry array nesting through a
// sequence of otherwise shallow declarations.
pub(crate) fn check_list_depth(node: Node<'_>, mut ty: &Type, mut depth: usize) -> Result<()> {
    while let Type::List(element) = ty {
        depth += 1;
        if depth > MAX_DEPTH {
            return Err(node.limit());
        }
        ty = element;
    }
    Ok(())
}

enum State {
    Pending,
    Resolving,
    Resolved(Type),
}

struct RecordIndex<'a> {
    record: usize,
    fields: HashMap<&'a str, usize>,
}

pub(crate) struct Types<'a> {
    pub(crate) numbers: NumberMode,
    pub(crate) records: Vec<Record>,
    // Walk declarations in source order. Only lookups use the hash table.
    declarations: Vec<(Node<'a>, State)>,
    indices: HashMap<&'a str, usize>,
    record_indices: HashMap<String, RecordIndex<'a>>,
}

impl<'a> Types<'a> {
    pub(crate) fn new(numbers: NumberMode) -> Self {
        Self {
            numbers,
            records: Vec::new(),
            declarations: Vec::new(),
            indices: HashMap::new(),
            record_indices: HashMap::new(),
        }
    }

    pub(crate) fn add(&mut self, node: Node<'a>) -> Result<()> {
        if node.has("typeParameters") {
            return Err(node.unsupported("Generic types are unsupported."));
        }
        self.indices
            .insert(node.get("name").identifier()?, self.declarations.len());
        self.declarations.push((node, State::Pending));
        Ok(())
    }

    pub(crate) fn resolve_all(&mut self) -> Result<()> {
        for index in 0..self.declarations.len() {
            self.resolve(index, 0)?;
        }
        Ok(())
    }

    pub(crate) fn number(&self, node: Node<'_>) -> Result<Type> {
        if self.numbers == NumberMode::Reject {
            return Err(node.reject(
                "L200",
                "Use --numbers js for JavaScript number semantics or bigint for exact integer arithmetic.",
            ));
        }
        Ok(Type::Number)
    }

    pub(crate) fn read(&mut self, node: Node<'a>) -> Result<Type> {
        self.read_at(node, 0)
    }

    fn read_at(&mut self, node: Node<'a>, depth: usize) -> Result<Type> {
        if depth > MAX_DEPTH {
            return Err(node.limit());
        }
        match node.kind() {
            "BooleanKeyword" => return Ok(Type::Boolean),
            "StringKeyword" => return Ok(Type::String),
            "BigIntKeyword" => return Ok(Type::BigInt),
            "NumberKeyword" => return self.number(node),
            "ParenthesizedType" => return self.read_at(node.get("type"), depth + 1),
            "ArrayType" => {
                let element = self.read_at(node.get("elementType"), depth + 1)?;
                return Ok(Type::List(Box::new(element)));
            }
            "TypeOperator"
                if node.operator() == "readonly" && node.get("type").kind() == "ArrayType" =>
            {
                return self.read_at(node.get("type"), depth + 1);
            }
            "TypeReference" if node.get("typeName").kind() == "Identifier" => {
                let name = node.get("typeName").text();
                if let Some(&index) = self.indices.get(name) {
                    if !node.has("typeArguments") {
                        return self.resolve(index, depth + 1);
                    }
                } else if matches!(name, "Array" | "ReadonlyArray")
                    && let [element] = node.list("typeArguments").as_slice()
                {
                    return Ok(Type::List(Box::new(self.read_at(*element, depth + 1)?)));
                }
            }
            _ => {}
        }
        Err(node.unsupported("Expected a supported scalar, array, or named record type."))
    }

    fn resolve(&mut self, index: usize, depth: usize) -> Result<Type> {
        let node = self.declarations[index].0;
        let name = node.get("name");
        if depth > MAX_DEPTH {
            return Err(name.limit());
        }
        match &self.declarations[index].1 {
            State::Resolving => {
                return Err(name.reject("L202", "Recursive type definitions are unsupported."));
            }
            State::Resolved(ty) => {
                check_list_depth(name, ty, depth)?;
                return Ok(ty.clone());
            }
            State::Pending => {}
        }
        self.declarations[index].1 = State::Resolving;
        let ty = if node.kind() == "InterfaceDeclaration" {
            if node.has("heritageClauses") {
                return Err(node.unsupported("Interface inheritance is unsupported."));
            }
            self.record(name, node, depth + 1)?
        } else {
            let alias = node.get("type");
            if alias.kind() == "TypeLiteral" {
                self.record(name, alias, depth + 1)?
            } else {
                self.read_at(alias, depth + 1)?
            }
        };
        self.declarations[index].1 = State::Resolved(ty.clone());
        Ok(ty)
    }

    fn record(&mut self, name: Node<'a>, node: Node<'a>, depth: usize) -> Result<Type> {
        let mut fields = Vec::new();
        let mut indices = HashMap::new();
        for member in node.list("members") {
            if member.kind() != "PropertySignature"
                || member.has("questionToken")
                || !member.has("type")
            {
                return Err(member.unsupported("Records require named, non-optional data fields."));
            }
            member.modifiers(&["ReadonlyKeyword"])?;
            let key = member.get("name").identifier()?;
            if key == "__proto__" || indices.insert(key, fields.len()).is_some() {
                return Err(member.unsupported("Duplicate or unsafe record field."));
            }
            fields.push((key.to_owned(), self.read_at(member.get("type"), depth)?));
        }
        if fields.is_empty() {
            return Err(name.unsupported("Empty record types are unsupported."));
        }
        let name = safe_name(name.text());
        self.record_indices.insert(
            name.clone(),
            RecordIndex {
                record: self.records.len(),
                fields: indices,
            },
        );
        self.records.push(Record {
            name: name.clone(),
            fields,
        });
        Ok(Type::Record(name))
    }

    pub(crate) fn field(&self, name: &str, key: &str) -> Option<&Type> {
        let index = self.record_indices.get(name)?;
        let field = *index.fields.get(key)?;
        Some(&self.records[index.record].fields[field].1)
    }

    pub(crate) fn field_count(&self, name: &str) -> usize {
        self.record_indices.get(name).map_or(0, |r| r.fields.len())
    }
}

#[cfg(test)]
mod tests {
    use crate::{CompileOptions, compile};

    #[test]
    fn forward_aliases_preserve_record_identity_and_dependency_order() {
        let source = "
            interface Data { values: Points }
            type Points = ReadonlyArray<P>;
            type P = { n: bigint };
            const d: Data = { values: [{ n: 1n }] };
        ";
        let code = compile(source, &CompileOptions::default()).unwrap();
        let point = code.find("structure «P»").unwrap();
        let data = code.find("structure «Data»").unwrap();
        assert!(point < data);
        assert!(code.contains("«values» : (List _root_.Generated.«P»)"));
        assert!(!code.contains("«Points»"));
    }

    #[test]
    fn structural_compatibility_does_not_make_two_records_identical() {
        let source = "
            interface A { n: bigint }
            interface B { n: bigint }
            function f(a: A): B { return a; }
        ";
        let errors = compile(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "L201");
    }

    #[test]
    fn cycles_through_array_fields_are_rejected() {
        let source = "interface A { bs: B[] } type B = { a: A };";
        let errors = compile(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "L202");
    }
}
