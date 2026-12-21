//! Closed, explicitly supplied ES modules. Discover dependencies in JavaScript
//! syntax, independent of compiler resolution, filesystem contents or Node.
use super::modules::{External, Module};
use super::{Digest, HashMap, HashSet, Node, Program, Sha256, unsupported};
use crate::ast::Syntax;
use crate::{CompileOptions, Diagnostic, Mode, Rejection, check, compiler_stack, diagnostics};
use serde::Serialize;
use std::fmt::Write;

type Checked<T> = std::result::Result<T, Vec<Diagnostic>>;

/// A reachable input, in discovery order. The entry is first.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JavaScriptModule {
    pub path: String,
    pub sha256: String,
}

/// A static module request in the supplied JavaScript, including re-exports.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ModuleRequest {
    pub importer: String,
    pub specifier: String,
    pub resolved: String,
}

/// One Lean module with the exact reachable input identities and request graph.
/// Linked programs use trusted lowering. They do not carry a byte certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JavaScriptBundle {
    pub code: String,
    pub modules: Vec<JavaScriptModule>,
    pub requests: Vec<ModuleRequest>,
}

fn valid(path: &str) -> bool {
    crate::project::valid_path(path) && (path.ends_with(".js") || path.ends_with(".mjs"))
}

// Permit dot segments only inside the declared logical root. Never guess a
// file extension, follow URL escapes or consult the current working directory.
fn resolve(importer: &str, specifier: &str) -> Option<String> {
    if !(specifier.starts_with("./") || specifier.starts_with("../"))
        || !(specifier.ends_with(".js") || specifier.ends_with(".mjs"))
    {
        return None;
    }
    let mut parts = importer.split('/').collect::<Vec<_>>();
    parts.pop();
    for part in specifier.split('/') {
        match part {
            "." => (),
            ".." => {
                parts.pop()?;
            }
            "" => return None,
            _ if crate::project::valid_path(part) => parts.push(part),
            _ => return None,
        }
    }
    let path = parts.join("/");
    valid(&path).then_some(path)
}

fn at(path: &str, message: impl Into<String>) -> Vec<Diagnostic> {
    diagnostics(path, "", vec![Rejection::at_start("JS_LINK", message)])
}

struct Unit<'a> {
    path: &'a str,
    source: &'a str,
    tree: Vec<Syntax>,
    edges: HashMap<Vec<u16>, usize>,
    chain: String,
}

impl Unit<'_> {
    fn error(&self, mut error: Rejection) -> Vec<Diagnostic> {
        write!(error.message, " Import chain: {}.", self.chain).unwrap();
        diagnostics(self.path, self.source, vec![error])
    }
}

/// Translate reachable JavaScript modules in memory. IDs use portable,
/// case-sensitive paths with explicit .js or .mjs extensions. No additional
/// file is loaded when resolving an import. Extra files do not enter the graph.
///
/// ~~~
/// let files = [
///     ("main.js", "import {inc} from './lib.js'; export const next = x => inc(x);"),
///     ("lib.js", "export function inc(x) { return x + 1n; }"),
/// ];
/// let bundle = leaner::compile_javascript_modules("main.js", &files, &Default::default()).unwrap();
/// assert_eq!(bundle.requests[0].resolved, "lib.js");
/// assert!(bundle.code.contains("def «next»"));
/// ~~~
pub fn compile_javascript_modules(
    entry: &str,
    files: &[(&str, &str)],
    options: &CompileOptions,
) -> Checked<JavaScriptBundle> {
    crate::validate_options(Mode::JavaScript, options).map_err(|e| diagnostics(entry, "", e))?;
    let mut sources = HashMap::new();
    for &(path, source) in files {
        if !valid(path) || sources.insert(path, source).is_some() {
            return Err(at(
                path,
                "Expected a unique portable .js or .mjs module ID.",
            ));
        }
    }
    let Some((&entry, _)) = sources.get_key_value(entry) else {
        return Err(at(entry, "The entry module was not supplied."));
    };
    let mut pending = vec![(entry, entry.to_string())];
    let mut ids = HashMap::from([(entry, 0)]);
    let mut units = Vec::new();
    let mut requests = Vec::new();
    // Discover each file once. Retain repeated requests in statement order.
    while units.len() < pending.len() {
        let (path, chain) = pending[units.len()].clone();
        let source = sources[path];
        let tree = check::javascript(source).map_err(|mut errors| {
            for error in &mut errors {
                write!(error.message, " Import chain: {chain}.").unwrap();
            }
            diagnostics(path, source, errors)
        })?;
        let mut unit = Unit {
            path,
            source,
            tree,
            edges: HashMap::new(),
            chain,
        };
        for item in Node::root(&unit.tree).list("body") {
            let Some(literal) = item.child("source") else {
                continue;
            };
            if !item.list("attributes").is_empty() {
                return Err(unit.error(unsupported(item)));
            }
            let spec = String::from_utf16(literal.units()).map_err(|_| {
                unit.error(literal.reject("JS_LINK", "A module path has an unpaired surrogate."))
            })?;
            let Some((&target, _)) =
                resolve(path, &spec).and_then(|p| sources.get_key_value(p.as_str()))
            else {
                return Err(unit.error(literal.reject("JS_LINK",
                    format!("Unresolved request {spec:?}. Supply an explicit relative .js or .mjs module."))));
            };
            let id = *ids.entry(target).or_insert_with(|| {
                pending.push((target, format!("{} -> {target}", unit.chain)));
                pending.len() - 1
            });
            unit.edges.insert(literal.units().to_owned(), id);
            requests.push(ModuleRequest {
                importer: path.into(),
                specifier: spec,
                resolved: target.into(),
            });
        }
        units.push(unit);
    }
    compiler_stack(|| link(&units, requests, &options.namespace))
        .map_err(|err| diagnostics(entry, "", vec![err]))?
}

enum Binding<'a> {
    Function(usize),
    Literal(&'a str),
}

struct Graph<'a> {
    units: &'a [Unit<'a>],
    modules: Vec<Module<'a>>,
    offsets: Vec<usize>,
}

impl<'a> Graph<'a> {
    // Follow re-exported bindings. A cycle of modules may be well-founded,
    // but a cycle of aliases with no declaration has no binding to call.
    fn lookup(&self, mut from: usize, mut reference: External<'a>) -> Checked<Binding<'_>> {
        let mut seen = HashSet::new();
        loop {
            let file = &self.units[from];
            let target = file.edges[reference.source.units()];
            let name = reference.imported;
            let module = &self.modules[target];
            if !module.internal
                && let Some((_, index)) = module.exports.iter().find(|(s, _)| *s == name)
            {
                return Ok(Binding::Function(self.offsets[target] + index));
            }
            if let Some((_, value)) = module.values.iter().find(|(s, _)| *s == name) {
                return Ok(Binding::Literal(value));
            }
            if seen.insert((target, name))
                && let Some((_, next)) = module.forwards.iter().find(|(s, _)| *s == name)
            {
                from = target;
                reference = *next;
                continue;
            }
            let path = self.units[target].path;
            return Err(file.error(reference.source.reject(
                "JS_LINK",
                format!("Missing or cyclic export {name:?} in {path}."),
            )));
        }
    }
}

fn link(
    units: &[Unit],
    requests: Vec<ModuleRequest>,
    namespace: &str,
) -> Checked<JavaScriptBundle> {
    let mut graph = Graph {
        units,
        modules: Vec::new(),
        offsets: Vec::new(),
    };
    let mut modules = Vec::new();
    let mut total = 0;
    let mut identity = String::from("-- ECMAScript modules in discovery order, entry first");
    for (i, unit) in units.iter().enumerate() {
        let module =
            Module::read(Node::root(&unit.tree), true, i == 0).map_err(|e| unit.error(e))?;
        let sha256 = format!("{:x}", Sha256::digest(unit.source));
        write!(identity, "\n-- {} SHA-256: {sha256}", unit.path).unwrap();
        modules.push(JavaScriptModule {
            path: unit.path.into(),
            sha256,
        });
        graph.offsets.push(total);
        total += module.functions.len();
        graph.modules.push(module);
    }
    let mut program = Program::default();
    let entry = &graph.modules[0];
    let mut exports = entry.exports.clone();
    let mut values = entry.values.clone();
    let key = |id: usize| format!("#fn{id}");
    for (i, module) in graph.modules.iter().enumerate() {
        let offset = graph.offsets[i];
        let mut constants = module.constants.clone();
        let mut globals = HashMap::new();
        for (j, f) in module.functions.iter().enumerate() {
            if let Some(name) = f.binding {
                globals.insert(name, key(offset + j));
            }
        }
        for &(local, reference) in &module.imports {
            match graph.lookup(i, reference)? {
                Binding::Function(id) => {
                    globals.insert(local, key(id));
                }
                Binding::Literal(value) => {
                    constants.insert(local, value.to_owned());
                }
            }
        }
        for &(name, reference) in &module.forwards {
            let binding = graph.lookup(i, reference)?;
            if i == 0 {
                match binding {
                    Binding::Function(id) => exports.push((name, id)),
                    Binding::Literal(value) => values.push((name, value.to_owned())),
                }
            }
        }
        for (j, f) in module.functions.iter().enumerate() {
            program
                .lower(f.node, Some(key(offset + j)), &globals, &constants)
                .map_err(|e| units[i].error(e))?;
        }
    }
    let code = program.render(
        namespace,
        &identity,
        &exports,
        &values,
        entry.internal,
        None,
    );
    Ok(JavaScriptBundle {
        code,
        modules,
        requests,
    })
}
