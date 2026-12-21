//! Resolve bindings by identity before any module code runs. Duplicated
//! star paths to one binding agree even if distinct modules re-export it
//! through aliases. A namespace import has its own local binding.
use super::{
    Checked, Digest, JavaScriptBundle, JavaScriptModule, ModuleRequest, Node, Sha256, Unit,
};
use crate::javascript::heap::{self, declarations, export_name};
use crate::{Result, javascript::unsupported};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

type Origin = (usize, String);

#[derive(Clone)]
enum Target {
    Local(Origin),
    Forward(usize, String),
}

#[derive(Default)]
struct Record<'a> {
    entries: BTreeMap<String, Target>,
    imports: Vec<(String, usize, String, Node<'a>)>,
    spaces: Vec<(String, usize)>,
    indirect: Vec<(usize, String, Node<'a>)>,
    stars: Vec<usize>,
    dependencies: Vec<usize>,
}

fn record<'a>(id: usize, unit: &'a Unit) -> Result<Record<'a>> {
    let mut r = Record::default();
    if unit.path.ends_with(".json") {
        r.entries
            .insert("default".into(), Target::Local((id, "*default*".into())));
        return Ok(r);
    }
    let items = Node::root(&unit.tree).list("body");
    let mut forwarded = HashMap::new();
    // A local export specifier can precede the corresponding import.
    for &node in &items {
        let Some(source) = node.child("source") else {
            continue;
        };
        let target = unit.edges[source.units()];
        r.dependencies.push(target);
        if node.js_kind() != "ImportDeclaration" {
            continue;
        }
        for s in node.list("specifiers") {
            let local = s.get("local").identifier()?;
            let name = match s.js_kind() {
                "ImportNamespaceSpecifier" => {
                    r.spaces.push((local.into(), target));
                    continue;
                }
                "ImportSpecifier" => export_name(s.get("imported"))?,
                "ImportDefaultSpecifier" => "default".into(),
                _ => return Err(unsupported(s)),
            };
            forwarded.insert(local, Target::Forward(target, name.clone()));
            r.imports.push((local.into(), target, name, s));
        }
    }
    for node in items {
        match node.js_kind() {
            "ExportAllDeclaration" => {
                let target = unit.edges[node.get("source").units()];
                if let Some(exported) = node.child("exported") {
                    r.entries.insert(
                        export_name(exported)?,
                        Target::Local((target, "*namespace*".into())),
                    );
                } else {
                    r.stars.push(target);
                }
            }
            "ExportNamedDeclaration" => {
                if let Some(declaration) = node.child("declaration") {
                    for local in declarations::names(declaration)? {
                        r.entries
                            .insert(local.into(), Target::Local((id, local.into())));
                    }
                }
                for s in node.list("specifiers") {
                    let name = export_name(s.get("exported"))?;
                    let binding = if let Some(source) = node.child("source") {
                        let target = unit.edges[source.units()];
                        let key = export_name(s.get("local"))?;
                        r.indirect.push((target, key.clone(), s));
                        Target::Forward(target, key)
                    } else {
                        let local = s.get("local").identifier()?;
                        forwarded
                            .get(local)
                            .cloned()
                            .unwrap_or_else(|| Target::Local((id, local.into())))
                    };
                    r.entries.insert(name, binding);
                }
            }
            "ExportDefaultDeclaration" => {
                let decl = node.get("declaration");
                let local = match decl.js_kind() {
                    "ClassDeclaration" | "FunctionDeclaration" => {
                        declarations::function_name(decl)?
                    }
                    _ => "*default*",
                };
                r.entries
                    .insert("default".into(), Target::Local((id, local.into())));
            }
            _ => {}
        }
    }
    Ok(r)
}

// ECMA-262 §16.2.1.7.2.2. One resolve set spans all alternatives.
fn resolve(
    records: &[Record],
    file: usize,
    export: &str,
) -> std::result::Result<Origin, &'static str> {
    let mut pending = vec![(file, export)];
    let mut seen = HashSet::new();
    let mut found = None;
    while let Some((id, name)) = pending.pop() {
        if !seen.insert((id, name)) {
            continue;
        }
        let r = &records[id];
        match r.entries.get(name) {
            Some(Target::Local(origin)) => {
                if found.is_some_and(|v| v != origin) {
                    return Err("Ambiguous");
                }
                found = Some(origin);
            }
            Some(Target::Forward(target, key)) => pending.push((*target, key.as_str())),
            None if name != "default" => {
                pending.extend(r.stars.iter().map(|&target| (target, name)))
            }
            None => {}
        }
    }
    found.cloned().ok_or("Missing or cyclic")
}

fn namespace(records: &[Record], file: usize) -> Vec<heap::Resolved> {
    let mut pending = vec![file];
    let mut seen = HashSet::new();
    let mut names = BTreeSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let r = &records[id];
        for name in r.entries.keys() {
            if id == file || name != "default" {
                names.insert(name);
            }
        }
        pending.extend(&r.stars);
    }
    let mut result = names
        .into_iter()
        .filter_map(|key| {
            let (id, local) = resolve(records, file, key).ok()?;
            Some((key.clone(), id, local))
        })
        .collect::<Vec<_>>();
    // Sort by UTF-16 code units, including array-index names.
    result.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
    result
}

fn evaluation_order(records: &[Record]) -> Vec<usize> {
    let mut order = Vec::new();
    let mut visiting = HashSet::new();
    let mut stack = vec![(0, false)];
    while let Some((i, complete)) = stack.pop() {
        if complete {
            order.push(i);
        } else if visiting.insert(i) {
            stack.push((i, true));
            stack.extend(records[i].dependencies.iter().rev().map(|&j| (j, false)));
        }
    }
    order
}

pub(super) fn link(
    units: &[Unit],
    requests: Vec<ModuleRequest>,
    namespace_name: &str,
) -> Checked<JavaScriptBundle> {
    let records = units
        .iter()
        .enumerate()
        .map(|(id, u)| record(id, u).map_err(|e| u.error(e)))
        .collect::<Checked<Vec<_>>>()?;
    let mut inputs = vec![];
    for (i, r) in records.iter().enumerate() {
        let unit = &units[i];
        let lookup = |target: usize, name: &str, s: Node| {
            resolve(&records, target, name).map_err(|why| {
                unit.error(s.reject(
                    "JS_LINK",
                    format!("{why} export {name:?} in {}.", units[target].path),
                ))
            })
        };
        let mut imports = vec![];
        let mut load_error = unit.load_error;
        for (name, target, key, s) in &r.imports {
            match lookup(*target, key, *s) {
                Ok((origin, local)) => imports.push((name.clone(), origin, local)),
                Err(e) if unit.eager => return Err(e),
                Err(_) => load_error = Some("syntaxError"),
            }
        }
        for (target, key, s) in &r.indirect {
            if let Err(e) = lookup(*target, key, *s) {
                if unit.eager {
                    return Err(e);
                }
                load_error = Some("syntaxError");
            }
        }
        inputs.push(heap::ModuleInput {
            root: Node::root(&unit.tree),
            path: unit.path,
            source: unit.source,
            load_error,
            requests: r.dependencies.clone(),
            spaces: r.spaces.clone(),
            imports,
            exports: namespace(&records, i),
        });
    }
    let entry = &mut inputs[0];
    let mut exports = vec![];
    for (name, origin, local) in &entry.exports {
        let alias = format!("*export{}*", exports.len());
        entry.imports.push((alias.clone(), *origin, local.clone()));
        exports.push((name.clone(), alias));
    }
    // Keep the usual verification entry points private to the driver.
    let body = entry.root.list("body");
    if !body.iter().any(|s| s.js_kind().starts_with("Export")) {
        for n in body.iter().filter(|s| s.js_kind() == "FunctionDeclaration") {
            let name = declarations::function_name(*n).map_err(|e| units[0].error(e))?;
            exports.push((name.into(), name.into()));
        }
    }
    let code = heap::linked(
        &inputs,
        &evaluation_order(&records),
        &exports,
        namespace_name,
    )
    .map_err(|(i, e)| units[i].error(e))?;
    let modules = units
        .iter()
        .map(|u| JavaScriptModule {
            path: u.path.into(),
            sha256: format!("{:x}", Sha256::digest(u.source)),
        })
        .collect();
    Ok(JavaScriptBundle {
        code,
        modules,
        requests,
    })
}
