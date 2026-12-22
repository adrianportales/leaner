//! Closed, explicitly supplied ES modules. Discover dependencies in JavaScript
//! syntax, independent of compiler resolution, filesystem contents or Node.
mod live;
use super::modules::{External, Module};
use super::{Digest, HashMap, HashSet, Node, Program, Sha256, unsupported};
use crate::ast::Syntax;
use crate::{CompileOptions, Diagnostic, Mode, Rejection, check, compiler_stack, diagnostics};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Checked<T> = std::result::Result<T, Vec<Diagnostic>>;

/// A potentially reachable input, in discovery order. The entry is first.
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

/// One Lean module with the input identities and static request graph.
/// Linked programs use trusted lowering. They do not carry a byte certificate.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct JavaScriptBundle {
    pub code: String,
    pub modules: Vec<JavaScriptModule>,
    pub requests: Vec<ModuleRequest>,
}

pub(crate) fn valid(path: &str, json: bool) -> bool {
    crate::project::valid_path(path)
        && (path.ends_with(".js") || path.ends_with(".mjs") || (json && path.ends_with(".json")))
}

// Permit dot segments only inside the declared logical root. Never guess a
// file extension, follow URL escapes or consult the current working directory.
fn resolve(importer: &str, specifier: &str) -> Option<String> {
    if !(specifier.starts_with("./") || specifier.starts_with("../"))
        || ![".js", ".mjs", ".json"]
            .iter()
            .any(|ext| specifier.ends_with(ext))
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
    valid(&path, true).then_some(path)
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
    eager: bool,
    load_error: Option<&'static str>,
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
/// Plain `export *` contributes unambiguous non-default names. Explicit
/// declarations take priority, and all named links must resolve uniquely.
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
    compile_with_parser(entry, files, options, false, None, |source| {
        check::javascript_goal(source, false, false)
    })
}

/// Resolve an explicit closed set of strict ECMAScript modules and lower
/// their initialization, live imports and namespace objects to the Lean heap.
/// The linker reads only the supplied sources, in discovery order.
/// JSON requests require an explicit type attribute. A computed dynamic
/// import conservatively includes the supplied inventory, while literal
/// imports include their target when present. Only static requests appear
/// in the request list. Runtime imports evaluate modules on demand.
pub fn compile_javascript_heap_modules(
    entry: &str,
    files: &[(&str, &str)],
    options: &CompileOptions,
) -> Checked<JavaScriptBundle> {
    compile_with_parser(entry, files, options, true, None, |source| {
        check::javascript_goal(source, false, true)
    })
}

/// An explicit binding supplied by a closed project host. The public
/// in-memory module APIs always use relative resolution only.
#[derive(Clone, Copy)]
pub(crate) struct ImportMapping<'a> {
    pub specifier: &'a str,
    pub target: &'a str,
}

pub(crate) fn compile_with_parser(
    entry: &str,
    files: &[(&str, &str)],
    options: &CompileOptions,
    heap: bool,
    mapping: Option<ImportMapping<'_>>,
    parse: impl Fn(&str) -> Result<Vec<Syntax>, Vec<Rejection>>,
) -> Checked<JavaScriptBundle> {
    let mode = if heap { Mode::Heap } else { Mode::JavaScript };
    crate::validate_options(mode, options).map_err(|e| diagnostics(entry, "", e))?;
    let (units, requests) = discover(entry, files, heap, mapping, parse)?;
    compiler_stack(|| {
        if heap {
            live::link(&units, requests, &options.namespace)
        } else {
            link(&units, requests, &options.namespace)
        }
    })
    .map_err(|err| diagnostics(entry, "", vec![err]))?
}

pub(crate) fn static_request<'a>(
    importer: &str,
    item: Node,
    literal: Node,
    sources: &HashMap<&'a str, &'a str>,
    heap: bool,
    mapping: Option<ImportMapping<'_>>,
) -> crate::Result<(String, &'a str)> {
    let attrs = item.list("attributes");
    if !heap && !attrs.is_empty() {
        return Err(unsupported(item));
    }
    let spec = String::from_utf16(literal.units())
        .map_err(|_| literal.reject("JS_LINK", "A module path has an unpaired surrogate."))?;
    if heap {
        let json = match attrs.as_slice() {
            [] => false,
            [a] if super::heap::export_name(a.get("key")).is_ok_and(|k| k == "type")
                && a.get("value")
                    .units()
                    .iter()
                    .copied()
                    .eq("json".encode_utf16()) =>
            {
                true
            }
            _ => return Err(item.reject("JS_LINK", "Unsupported import attributes.")),
        };
        if json != spec.ends_with(".json") {
            return Err(literal.reject(
                "JS_LINK",
                "Only JSON modules require the type 'json' attribute.",
            ));
        }
    }
    if let Some(binding) = mapping.filter(|m| m.specifier == spec) {
        let Some((&target, _)) = sources.get_key_value(binding.target) else {
            return Err(literal.reject(
                "JS_LINK",
                format!(
                    "Unresolved request {spec:?}. Missing captured module {}.",
                    binding.target
                ),
            ));
        };
        return Ok((spec, target));
    }
    let Some((&target, _)) =
        resolve(importer, &spec).and_then(|p| sources.get_key_value(p.as_str()))
    else {
        let extensions = if heap {
            ".js, .mjs or .json"
        } else {
            ".js or .mjs"
        };
        return Err(literal.reject(
            "JS_LINK",
            format!(
                "Unresolved request {spec:?}. Supply an explicit relative {extensions} module."
            ),
        ));
    };
    Ok((spec, target))
}

fn discover<'a>(
    entry: &str,
    files: &[(&'a str, &'a str)],
    heap: bool,
    mapping: Option<ImportMapping<'_>>,
    parse: impl Fn(&str) -> Result<Vec<Syntax>, Vec<Rejection>>,
) -> Checked<(Vec<Unit<'a>>, Vec<ModuleRequest>)> {
    let mut sources = HashMap::new();
    for &(path, source) in files {
        if !valid(path, heap && path != entry) || sources.insert(path, source).is_some() {
            return Err(at(
                path,
                if heap && path != entry {
                    "Expected a unique portable .js, .mjs or .json module ID."
                } else {
                    "Expected a unique portable .js or .mjs module ID."
                },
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
    // Finish the static closure first. Errors in modules reachable only
    // through import() reject its Promise at load time. Tool failures and
    // unsupported lowering still stop compilation.
    let mut deferred = BTreeMap::new();
    let mut eager = true;
    loop {
        if units.len() == pending.len() {
            let Some((target, chain)) = deferred.pop_first() else {
                break;
            };
            if ids.contains_key(target) {
                continue;
            }
            eager = false;
            ids.insert(target, pending.len());
            pending.push((target, chain));
        }
        let (path, chain) = pending[units.len()].clone();
        let source = sources[path];
        let mut load_error = None;
        let tree = if path.ends_with(".json") {
            // No source text from JSON enters the JavaScript parser. The
            // Lean JSON grammar constructs the default export from its bytes.
            vec![Syntax::default()]
        } else {
            match parse(source) {
                Ok(tree) => tree,
                Err(errors) if !eager && errors.iter().all(|e| e.code == "JS_SYNTAX") => {
                    load_error = Some("syntaxError");
                    vec![Syntax::default()]
                }
                Err(mut errors) => {
                    for error in &mut errors {
                        write!(error.message, " Import chain: {chain}.").unwrap();
                    }
                    return Err(diagnostics(path, source, errors));
                }
            }
        };
        let mut unit = Unit {
            path,
            source,
            tree,
            edges: HashMap::new(),
            chain,
            eager,
            load_error,
        };
        for item in Node::root(&unit.tree).list("body") {
            let Some(literal) = item.child("source") else {
                continue;
            };
            let (spec, target) = match static_request(path, item, literal, &sources, heap, mapping)
            {
                Ok(edge) => edge,
                Err(error) if eager => return Err(unit.error(error)),
                Err(_) => {
                    unit.load_error = Some("typeError");
                    break;
                }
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
        if unit.load_error.is_some() {
            unit.tree = vec![Syntax::default()];
        } else if heap {
            let mut dynamic = BTreeSet::new();
            for expr in Node::root(&unit.tree)
                .all()
                .filter(|n| n.js_kind() == "ImportExpression")
            {
                let spec = expr.get("source");
                if spec.kind() != "string" {
                    dynamic.extend(sources.keys().copied());
                    break;
                }
                if let Ok(name) = String::from_utf16(spec.units())
                    && let Some(id) = resolve(path, &name)
                    && let Some((&target, _)) = sources.get_key_value(id.as_str())
                {
                    dynamic.insert(target);
                }
            }
            for target in dynamic {
                if !ids.contains_key(target) {
                    deferred
                        .entry(target)
                        .or_insert_with(|| format!("{} -> {target}", unit.chain));
                }
            }
        }
        units.push(unit);
    }
    Ok((units, requests))
}

#[derive(Clone, Copy)]
enum Binding<'a> {
    Function(usize),
    Literal(&'a str),
}

enum Export<'a> {
    Local { name: &'a str, value: Binding<'a> },
    Forward(External<'a>),
}

struct Links<'a> {
    offset: usize,
    explicit: HashMap<&'a str, Export<'a>>,
    stars: Vec<usize>,
}

enum Resolution<'a> {
    Found(Binding<'a>),
    Missing,
    Ambiguous,
}

struct Graph<'a> {
    units: &'a [Unit<'a>],
    links: Vec<Links<'a>>,
}

impl<'a> Graph<'a> {
    fn new(units: &'a [Unit<'a>], modules: &'a [Module<'a>]) -> Self {
        let mut offset = 0;
        let mut links = Vec::new();
        for (unit, module) in units.iter().zip(modules) {
            let mut explicit = HashMap::new();
            let mut local = |name, value| {
                let binding = module.local_names.get(name).copied().unwrap_or(name);
                explicit.insert(
                    name,
                    Export::Local {
                        name: binding,
                        value,
                    },
                );
            };
            // Internal entry points cannot be imported through a cycle.
            if !module.internal {
                for &(name, index) in &module.exports {
                    local(name, Binding::Function(offset + index));
                }
            }
            for (name, value) in &module.values {
                local(*name, Binding::Literal(value));
            }
            for &(name, reference) in &module.forwards {
                explicit.insert(name, Export::Forward(reference));
            }
            let stars = module.stars.iter().map(|s| unit.edges[s.units()]).collect();
            links.push(Links {
                offset,
                explicit,
                stars,
            });
            offset += module.functions.len();
        }
        Self { units, links }
    }

    // GetExportedNames (§16.2.1.7.2.1). The entry's explicit exports are
    // emitted separately. Collect candidates only along star edges, including
    // names that may turn out to be ambiguous. Keep output order deterministic.
    fn star_names(&self) -> BTreeSet<&'a str> {
        let entry = &self.links[0];
        let mut names = BTreeSet::new();
        let mut seen = HashSet::from([0]);
        let mut pending = entry.stars.clone();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let links = &self.links[id];
            for &name in links.explicit.keys() {
                if name != "default" && !entry.explicit.contains_key(name) {
                    names.insert(name);
                }
            }
            pending.extend(&links.stars);
        }
        names
    }

    // ResolveExport (§16.2.1.7.2.2). A named edge replaces every star
    // alternative at that node. All remaining branches must reach at most
    // one (module, local binding) pair, regardless of the value it holds.
    // An iterative worklist shares the resolve set across branches.
    fn resolve(&self, start: usize, name: &'a str) -> Resolution<'a> {
        let mut pending = vec![(start, name)];
        let mut seen = HashSet::new();
        let mut found = None;
        while let Some((id, name)) = pending.pop() {
            if !seen.insert((id, name)) {
                continue;
            }
            let links = &self.links[id];
            match links.explicit.get(name) {
                Some(Export::Local { name: local, value }) => {
                    let origin = (id, *local);
                    if let Some((previous, _)) = found
                        && previous != origin
                    {
                        return Resolution::Ambiguous;
                    }
                    found = Some((origin, *value));
                }
                Some(Export::Forward(next)) => {
                    let target = self.units[id].edges[next.source.units()];
                    pending.push((target, next.imported));
                }
                None if name != "default" => {
                    pending.extend(links.stars.iter().map(|&target| (target, name)));
                }
                None => {}
            }
        }
        match found {
            Some((_, value)) => Resolution::Found(value),
            None => Resolution::Missing,
        }
    }

    // Imported names and explicit indirect exports must resolve, even if
    // the binding is never used by an exported function.
    fn lookup(&self, from: usize, reference: External<'a>) -> Checked<Binding<'a>> {
        let file = &self.units[from];
        let target = file.edges[reference.source.units()];
        let name = reference.imported;
        let problem = match self.resolve(target, name) {
            Resolution::Found(binding) => return Ok(binding),
            Resolution::Missing => "Missing or cyclic",
            Resolution::Ambiguous => "Ambiguous",
        };
        let path = self.units[target].path;
        Err(file.error(
            reference
                .source
                .reject("JS_LINK", format!("{problem} export {name:?} in {path}.")),
        ))
    }
}

fn link(
    units: &[Unit],
    requests: Vec<ModuleRequest>,
    namespace: &str,
) -> Checked<JavaScriptBundle> {
    let mut parsed = Vec::new();
    let mut modules = Vec::new();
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
        parsed.push(module);
    }
    let graph = Graph::new(units, &parsed);
    let mut program = Program::default();
    let entry = &parsed[0];
    let mut exports = entry.exports.clone();
    let mut values = entry.values.clone();
    let mut expose = |name, binding| match binding {
        Binding::Function(id) => exports.push((name, id)),
        Binding::Literal(value) => values.push((name, value.to_owned())),
    };
    let key = |id: usize| format!("#fn{id}");
    let callees = parsed
        .iter()
        .flat_map(|m| &m.functions)
        .enumerate()
        .map(|(i, f)| super::Callable::new(key(i), f.node))
        .collect::<Vec<_>>();
    for (i, module) in parsed.iter().enumerate() {
        let offset = graph.links[i].offset;
        let mut constants = module.constants.clone();
        let mut globals = HashMap::new();
        for (j, f) in module.functions.iter().enumerate() {
            if let Some(name) = f.binding {
                globals.insert(name, callees[offset + j].clone());
            }
        }
        for &(local, reference) in &module.imports {
            match graph.lookup(i, reference)? {
                Binding::Function(id) => {
                    globals.insert(local, callees[id].clone());
                }
                Binding::Literal(value) => {
                    constants.insert(local, value.to_owned());
                }
            }
        }
        for &(name, reference) in &module.forwards {
            let binding = graph.lookup(i, reference)?;
            if i == 0 {
                expose(name, binding);
            }
        }
        for (j, f) in module.functions.iter().enumerate() {
            program
                .lower(f.node, Some(key(offset + j)), &globals, &constants)
                .map_err(|e| units[i].error(e))?;
        }
    }
    for name in graph.star_names() {
        // Unlike a named import, an ambiguous star name is simply absent
        // from the observable exports of the entry.
        if let Resolution::Found(binding) = graph.resolve(0, name) {
            expose(name, binding);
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
