//! Only declarations and static links can affect instantiation. A module
//! never calls a function or reads an imported binding during evaluation.
//! After instantiation all admitted module bindings are immutable.
use super::{HashMap, Node, Result, unsupported};

pub(super) struct Function<'a> {
    pub binding: Option<&'a str>,
    pub node: Node<'a>,
}

#[derive(Clone, Copy)]
pub(super) struct External<'a> {
    pub source: Node<'a>,
    pub imported: &'a str,
}

#[derive(Default)]
pub(super) struct Module<'a> {
    pub functions: Vec<Function<'a>>,
    pub constants: HashMap<&'a str, String>,
    pub exports: Vec<(&'a str, usize)>,
    pub values: Vec<(&'a str, String)>,
    pub internal: bool,
    pub imports: Vec<(&'a str, External<'a>)>,
    pub forwards: Vec<(&'a str, External<'a>)>,
}

fn literal(e: Node) -> Result<String> {
    Ok(match e.kind() {
        "null" => ".null".into(),
        "boolean" => format!("(.bool {})", e.text()),
        "number" => format!("(.number (.ofBits 0x{}))", e.text()),
        "bigint" => format!("(.bigint {})", e.text()),
        "string" => format!("(.string {:?})", e.units()),
        "UnaryExpression" if e.operator() == "-" => {
            let arg = e.get("argument");
            match arg.kind() {
                "number" => {
                    let word = u64::from_str_radix(arg.text(), 16).map_err(|_| unsupported(arg))?;
                    format!("(.number (.ofBits 0x{:016x}))", word ^ (1 << 63))
                }
                "bigint" => format!("(.bigint (-{}))", arg.text()),
                _ => return Err(unsupported(e)),
            }
        }
        _ => return Err(unsupported(e)),
    })
}

impl<'a> Module<'a> {
    fn register(&mut self, name: Option<&'a str>, function: Node<'a>, export: Option<&'a str>) {
        if let Some(key) = export {
            self.exports.push((key, self.functions.len()));
        }
        self.functions.push(Function {
            binding: name,
            node: function,
        });
    }

    pub(super) fn read(root: Node<'a>, linked: bool, entry: bool) -> Result<Self> {
        let mut module = Self::default();
        let mut aliases = Vec::new();
        let mut declared_exports = false;
        for item in root.list("body") {
            let (decl, exported, default) = match item.kind() {
                "EmptyStatement" | "Directive" => continue,
                "ImportDeclaration" if linked => {
                    for spec in item.list("specifiers") {
                        let imported = match spec.kind() {
                            "ImportSpecifier" => spec.get("imported").identifier()?,
                            "ImportDefaultSpecifier" => "default",
                            _ => return Err(unsupported(spec)),
                        };
                        module.imports.push((
                            spec.get("local").identifier()?,
                            External {
                                source: item.get("source"),
                                imported,
                            },
                        ));
                    }
                    continue;
                }
                "ExportNamedDeclaration" if linked && item.has("source") => {
                    declared_exports = true;
                    for spec in item.list("specifiers") {
                        module.forwards.push((
                            spec.get("exported").identifier()?,
                            External {
                                source: item.get("source"),
                                imported: spec.get("local").identifier()?,
                            },
                        ));
                    }
                    continue;
                }
                "ExportNamedDeclaration" if item.has("source") => return Err(unsupported(item)),
                "ExportNamedDeclaration" if !item.has("declaration") => {
                    declared_exports = true;
                    for spec in item.list("specifiers") {
                        aliases.push((
                            spec.get("exported").identifier()?,
                            spec.get("local"),
                            false,
                        ));
                    }
                    continue;
                }
                "ExportNamedDeclaration" => (item.get("declaration"), true, false),
                "ExportDefaultDeclaration" => (item.get("declaration"), true, true),
                _ => (item, false, false),
            };
            declared_exports |= exported;
            match decl.kind() {
                "FunctionDeclaration" | "ArrowFunctionExpression" | "FunctionExpression" => {
                    if decl.kind() == "FunctionExpression" && decl.has("id") {
                        return Err(unsupported(decl));
                    }
                    let name = decl.child("id").map(|id| id.text());
                    let export = if default {
                        Some("default")
                    } else {
                        name.filter(|_| exported)
                    };
                    module.register(name, decl, export);
                }
                "VariableDeclaration" if decl.declaration_kind() == "const" => {
                    for d in decl.list("declarations") {
                        let name = d.get("id").identifier()?;
                        let init = d.child("init").ok_or_else(|| unsupported(d))?;
                        if matches!(
                            init.kind(),
                            "ArrowFunctionExpression" | "FunctionExpression"
                        ) {
                            if init.has("id") {
                                return Err(unsupported(init));
                            }
                            module.register(Some(name), init, exported.then_some(name));
                        } else {
                            let value = literal(init)?;
                            if exported {
                                module.values.push((name, value.clone()));
                            }
                            module.constants.insert(name, value);
                        }
                    }
                }
                "Identifier" if default => {
                    // Unlike an export specifier, this expression reads its
                    // binding now. Only function declarations are hoisted.
                    let name = decl.identifier()?;
                    let forward = !module.constants.contains_key(name)
                        && !module.functions.iter().any(|f| f.binding == Some(name));
                    aliases.push(("default", decl, forward));
                }
                _ if default => module.values.push(("default", literal(decl)?)),
                _ => return Err(unsupported(decl)),
            }
        }
        for (name, local, forward) in aliases {
            let id = local.identifier()?;
            if !forward && let Some(value) = module.constants.get(id) {
                module.values.push((name, value.clone()));
                continue;
            }
            // Re-exporting an import by specifier is a live link. An
            // immediate default expression may instead encounter the TDZ.
            if !forward && let Some((_, target)) = module.imports.iter().find(|(n, _)| *n == id) {
                module.forwards.push((name, *target));
                continue;
            }
            let index = module
                .functions
                .iter()
                .position(|f| {
                    f.binding == Some(id) && (!forward || f.node.kind() == "FunctionDeclaration")
                })
                .ok_or_else(|| unsupported(local))?;
            module.exports.push((name, index));
        }
        if entry && !declared_exports {
            // Expose named declarations for verification inside the module.
            // This does not add exports to the JavaScript source model.
            module.internal = true;
            module.exports.extend(
                module
                    .functions
                    .iter()
                    .enumerate()
                    .filter_map(|(i, f)| f.binding.map(|name| (name, i))),
            );
        }
        if entry
            && module.exports.is_empty()
            && module.values.is_empty()
            && module.forwards.is_empty()
        {
            return Err(root.reject(
                "JS_EXPORT",
                "Expected a named function or an exported declaration.",
            ));
        }
        Ok(module)
    }
}
