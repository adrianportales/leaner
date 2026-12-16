//! Resolve a closed module, visiting references in source order. Emission is
//! topological, but reads in initializers must also be safe in JavaScript order.
use crate::Result;
use crate::ast::Node;
use crate::expressions::Body;
use crate::ir::{Definition, Model, NumberMode};
use crate::names::safe_name;
use crate::types::Types;
use std::collections::{HashMap, HashSet};

// Each nested visit retains the syntax traversal above its reference.
// A simple forward function call typically contributes six levels here.
const MAX_DEPENDENCY_DEPTH: usize = 1024;

struct Entry<'a> {
    node: Node<'a>,
    name: String,
    state: State,
}

enum State {
    Pending,
    Visiting,
    // The last const initializer (one-based declaration index) that must have
    // run before this definition can be used. Zero means no prerequisite.
    Done { index: usize, requires: usize },
}

pub(crate) struct Module<'a> {
    pub types: Types<'a>,
    pub names: HashSet<String>,
    pub enum_values: HashMap<u32, f64>,
    entries: Vec<Entry<'a>>,
    by_symbol: HashMap<u32, usize>,
    definitions: Vec<Definition>,
    depth: usize,
}

pub(crate) fn lower(file: Node<'_>, numbers: NumberMode) -> Result<Model> {
    let mut module = Module {
        types: Types::new(numbers),
        names: HashSet::new(),
        enum_values: HashMap::new(),
        entries: Vec::new(),
        by_symbol: HashMap::new(),
        definitions: Vec::new(),
        depth: 0,
    };
    for stmt in file.list("statements") {
        match stmt.kind() {
            "EmptyStatement" => {}
            "InterfaceDeclaration" | "TypeAliasDeclaration" => {
                stmt.modifiers(&["ExportKeyword"])?;
                module.register(stmt.get("name"))?;
                module.types.add(stmt)?;
            }
            "EnumDeclaration" => module.add_enum(stmt)?,
            "FunctionDeclaration" => {
                stmt.modifiers(&["ExportKeyword", "DefaultKeyword"])?;
                module.add(stmt)?;
            }
            "VariableStatement" => {
                stmt.modifiers(&["ExportKeyword"])?;
                let list = stmt.get("declarationList");
                if list.declaration_kind() != "const" {
                    return Err(stmt.unsupported("Module-level values must be const."));
                }
                for decl in list.list("declarations") {
                    module.add(decl)?;
                }
            }
            _ => return Err(stmt.unsupported("Expected a function, const, numeric const enum, type alias or interface in a single self-contained module.")),
        }
    }
    module.types.resolve_all()?;
    for i in 0..module.entries.len() {
        module.visit(i, module.entries[i].node)?;
    }
    Ok(Model {
        records: module.types.records,
        definitions: module.definitions,
    })
}

impl<'a> Module<'a> {
    fn register(&mut self, id: Node<'a>) -> Result<String> {
        let name = safe_name(id.identifier()?);
        if !self.names.insert(name.clone()) {
            return Err(id.reject(
                "L102",
                "Duplicate declarations and declaration merging are unsupported.",
            ));
        }
        Ok(name)
    }

    fn add(&mut self, node: Node<'a>) -> Result<()> {
        let id = node
            .child("name")
            .ok_or_else(|| node.unsupported("A function name is required."))?;
        let name = self.register(id)?;
        self.by_symbol.insert(id.symbol()?, self.entries.len());
        self.entries.push(Entry {
            node,
            name,
            state: State::Pending,
        });
        Ok(())
    }

    fn add_enum(&mut self, node: Node<'a>) -> Result<()> {
        node.modifiers(&["ExportKeyword", "ConstKeyword"])?;
        if !node
            .list("modifiers")
            .iter()
            .any(|m| m.kind() == "ConstKeyword")
        {
            return Err(node.unsupported("Only numeric const enums are supported."));
        }
        if self.types.numbers != NumberMode::Js {
            return Err(node.unsupported("Numeric const enums require --numbers js."));
        }
        self.register(node.get("name"))?;
        for member in node.list("members") {
            let id = member.get("name");
            if id.identifier()? == "__proto__" {
                return Err(id.unsupported("Unsupported enum member name."));
            }
            let value = member.constant().filter(|v| v.is_finite()).ok_or_else(|| {
                member.unsupported("Expected a finite numeric const enum member.")
            })?;
            // tsc inlines both signed zeros as the literal 0.
            self.enum_values
                .insert(id.symbol()?, if value == 0.0 { 0.0 } else { value });
        }
        Ok(())
    }

    pub fn resolve(&mut self, id: Node<'a>, requires: &mut usize) -> Result<&Definition> {
        let entry = *self.by_symbol.get(&id.symbol()?).ok_or_else(|| {
            id.unsupported(
                "Only direct references to local values and module definitions are supported.",
            )
        })?;
        let (index, dependency) = self.visit(entry, id)?;
        *requires = (*requires).max(dependency);
        Ok(&self.definitions[index])
    }

    fn visit(&mut self, i: usize, reference: Node<'a>) -> Result<(usize, usize)> {
        let entry = &mut self.entries[i];
        match entry.state {
            State::Done { index, requires } => return Ok((index, requires)),
            State::Visiting => {
                return Err(reference.reject(
                    "L300",
                    "Cyclic dependencies and recursion require a termination argument.",
                ));
            }
            State::Pending => {}
        }
        entry.state = State::Visiting;
        let node = entry.node;
        let name = entry.name.clone();
        self.depth += reference.depth() + 1;
        if self.depth > MAX_DEPENDENCY_DEPTH {
            return Err(reference.limit());
        }

        let mut body = Body::new(self);
        let order = i + 1;
        let def = if node.kind() == "FunctionDeclaration" {
            body.function(name, node)?
        } else {
            let init = node
                .child("initializer")
                .ok_or_else(|| node.unsupported("A const initializer is required."))?;
            if init.kind() == "ArrowFunction" {
                if let Some(ty) = node.child("type") {
                    return Err(
                        ty.unsupported("Annotate the arrow parameters and return type directly.")
                    );
                }
                body.requires = order;
                body.function(name, init)?
            } else {
                let expected = node
                    .child("type")
                    .map(|ty| body.module.types.read(ty))
                    .transpose()?;
                let value = body.expression(init, expected.as_ref())?;
                if body.requires >= order {
                    return Err(node.reject(
                        "L301",
                        "An initializer may access a const before initialization through a call.",
                    ));
                }
                body.requires = order;
                Definition {
                    name,
                    params: None,
                    value,
                }
            }
        };
        let requires = body.requires;
        self.depth -= reference.depth() + 1;
        let index = self.definitions.len();
        self.entries[i].state = State::Done { index, requires };
        self.definitions.push(def);
        Ok((index, requires))
    }
}
