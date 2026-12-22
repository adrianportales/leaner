//! Resolve emitted static ES module requests without requiring a successful
//! lowering. Inspect every reachable sibling even after an unresolved edge.
use super::{HelperPackage, ProjectBuild, ProjectSnapshot};
use crate::ast::{Node, Syntax};
use crate::evidence::codec::{MAX_ITEMS, hash};
use crate::javascript::link::{static_request, valid};
use crate::{Diagnostic, JavaScriptModule, Rejection, check, diagnostics};
use serde::Serialize;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum LoadKind {
    Import,
    Reexport,
    Dynamic,
}

/// Locations are half-open UTF-16 offsets of the specifier expression in
/// the emitted JavaScript including its BOM. Computed requests and invalid
/// Unicode have no string representation. Both block this static profile.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoadRequest {
    pub importer: String,
    pub kind: LoadKind,
    pub start: usize,
    pub end: usize,
    pub specifier: Option<String>,
    pub resolved: Option<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct LoadPlan {
    pub entry: Option<String>,
    pub modules: Vec<JavaScriptModule>,
    pub requests: Vec<LoadRequest>,
    pub blockers: Vec<Diagnostic>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub helper: Option<HelperPackage>,
}

impl LoadPlan {
    /// Static request closure only. Binding checks and lowering can still fail.
    pub fn is_closed(&self) -> bool {
        self.entry.is_some() && self.blockers.is_empty()
    }
}

impl ProjectBuild {
    /// Inventory the JavaScript writes, even when the compiler recorded
    /// admission blockers. Invalid evidence and parser tool failures are errors.
    pub fn load_plan(&self, snapshot: &ProjectSnapshot) -> Result<LoadPlan, Vec<Diagnostic>> {
        let inputs = self.javascript_inputs(snapshot)?;
        inventory_with_parser(
            inputs.entry,
            &inputs.files,
            inputs.blockers,
            inputs.helper.as_ref(),
            |source| check::javascript_goal(source, false, true),
        )
    }
}

// Use source order, independent of the parser's flat transport and the
// hash maps used for child lookups. Only the actual module body is scanned.
fn request_sites(root: Node<'_>) -> Vec<(Node<'_>, Node<'_>, LoadKind)> {
    let mut nodes = root.list("body");
    let mut sites = Vec::new();
    while let Some(node) = nodes.pop() {
        let kind = match node.js_kind() {
            "ImportDeclaration" => Some(LoadKind::Import),
            "ExportNamedDeclaration" | "ExportAllDeclaration" => Some(LoadKind::Reexport),
            "ImportExpression" => Some(LoadKind::Dynamic),
            _ => None,
        };
        if let Some(kind) = kind
            && let Some(spec) = node.child("source")
        {
            sites.push((node, spec, kind));
        }
        nodes.extend(node.children());
    }
    sites.sort_by_key(|(node, _, _)| node.span().0);
    sites
}

pub(super) fn inventory_with_parser(
    entry: Option<&str>,
    files: &[(&str, &str)],
    blockers: Vec<Diagnostic>,
    helper: Option<&HelperPackage>,
    parse: impl Fn(&str) -> Result<Vec<Syntax>, Vec<Rejection>>,
) -> Result<LoadPlan, Vec<Diagnostic>> {
    let mut plan = LoadPlan {
        entry: entry.map(str::to_owned),
        modules: vec![],
        requests: vec![],
        helper: None,
        blockers,
    };
    let Some(entry) = entry else { return Ok(plan) };
    let sources: HashMap<_, _> = files.iter().copied().collect();
    let mut pending = VecDeque::from([(entry, entry.to_owned())]);
    let mut seen = HashSet::from([entry]);
    while let Some((path, chain)) = pending.pop_front() {
        let source = sources[path];
        plan.modules.push(JavaScriptModule {
            path: path.into(),
            sha256: hash(source.as_bytes()),
        });
        let mut report = |mut errors: Vec<Rejection>| {
            if errors.is_empty() {
                return Ok(());
            }
            if plan.blockers.len() + errors.len() > MAX_ITEMS {
                return Err(diagnostics(
                    path,
                    source,
                    vec![Rejection::at_start(
                        "JS_LOAD_LIMIT",
                        "Too many load plan diagnostics.",
                    )],
                ));
            }
            for error in &mut errors {
                write!(error.message, " Import chain: {chain}.").unwrap();
            }
            let tool_error = errors.iter().any(|e| e.code.starts_with("CLI_"));
            let items = diagnostics(path, source, errors);
            if tool_error {
                return Err(items);
            }
            plan.blockers.extend(items);
            Ok(())
        };
        if !valid(path, false) {
            report(vec![Rejection::at_start(
                "JS_LINK",
                "Invalid JavaScript module ID.",
            )])?;
            continue;
        }
        let tree = match parse(source) {
            Ok(tree) => tree,
            Err(errors) => {
                report(errors)?;
                continue;
            }
        };
        let root = Node::root(&tree);
        let mut errors = vec![];
        // Candidate eval/Function trees have their own offsets. Never
        // attribute a load inside one of them to the outer module text.
        if root.has("fragments") {
            errors.push(root.reject(
                "JS_DYNAMIC",
                "Dynamic code candidates are outside the static load profile.",
            ));
        }
        for (item, spec, kind) in request_sites(root) {
            let resolved = if kind == LoadKind::Dynamic {
                errors.push(spec.reject(
                    "JS_DYNAMIC",
                    "Dynamic imports are outside the static load profile.",
                ));
                None
            } else {
                let mapping = helper.map(HelperPackage::mapping);
                match static_request(path, item, spec, &sources, false, mapping) {
                    Ok((_, target)) => {
                        if seen.insert(target) {
                            pending.push_back((target, format!("{chain} -> {target}")));
                        }
                        Some(target.to_owned())
                    }
                    Err(error) => {
                        errors.push(error);
                        None
                    }
                }
            };
            let (start, length) = spec.span();
            plan.requests.push(LoadRequest {
                importer: path.into(),
                kind,
                start,
                end: start + length,
                specifier: (spec.kind() == "string")
                    .then(|| String::from_utf16(spec.units()).ok())
                    .flatten(),
                resolved,
            });
        }
        report(errors)?;
    }
    plan.helper = helper.cloned().and_then(|pkg| {
        pkg.requested_by(
            plan.modules.iter().map(|m| m.path.as_str()),
            plan.requests
                .iter()
                .filter(|r| r.kind != LoadKind::Dynamic)
                .filter_map(|r| Some((r.importer.as_str(), r.specifier.as_deref()?))),
        )
    });
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn inventory(
        entry: Option<&str>,
        files: &[(&str, &str)],
        blockers: Vec<Diagnostic>,
    ) -> Result<LoadPlan, Vec<Diagnostic>> {
        inventory_with_parser(entry, files, blockers, None, |source| {
            check::javascript_goal(source, false, true)
        })
    }

    #[test]
    fn emitted_helper_requests_are_followed_even_without_compiler_edges() {
        let files = [
            (
                "dist/app.js",
                "import { h } from './helper.js'; import './helper.js';",
            ),
            ("dist/helper.js", "import './app.js'; export const h = 1;"),
            ("dist/unused.js", "not a module"),
        ];
        let plan = inventory(Some("dist/app.js"), &files, vec![]).unwrap();
        assert!(plan.is_closed());
        assert_eq!(plan.modules.len(), 2);
        assert_eq!(plan.requests.len(), 3);
        assert_eq!(plan.requests[2].resolved.as_deref(), Some("dist/app.js"));
        let missing = inventory(Some("dist/app.js"), &files[..1], vec![]).unwrap();
        assert!(!missing.is_closed());
        assert_eq!(missing.blockers.len(), 2);
        assert!(missing.blockers[0].message.contains("./helper.js"));
    }

    #[test]
    fn dynamic_requests_include_literal_and_computed_sites_in_source_order() {
        let js = "/* 🦀 */ import('./dep.js'); export const f = x => import(x); export * from './dep.js';";
        let files = [("dist/main.js", js), ("dist/dep.js", "export const x = 1;")];
        let plan = inventory(Some("dist/main.js"), &files, vec![]).unwrap();
        assert!(!plan.is_closed());
        assert_eq!(plan.modules.len(), 2);
        assert_eq!(plan.requests.len(), 3);
        assert_eq!(plan.requests[0].kind, LoadKind::Dynamic);
        assert_eq!(plan.requests[0].specifier.as_deref(), Some("./dep.js"));
        assert_eq!(
            plan.requests[0].start,
            "/* 🦀 */ import(".encode_utf16().count()
        );
        assert_eq!(plan.requests[0].resolved, None);
        assert_eq!(plan.requests[1].kind, LoadKind::Dynamic);
        assert_eq!(plan.requests[1].specifier, None);
        assert_eq!(plan.requests[2].kind, LoadKind::Reexport);
        assert_eq!(plan.blockers.len(), 2);
        assert!(plan.blockers.iter().all(|d| d.code == "JS_DYNAMIC"));
    }

    #[test]
    fn inventory_retains_valid_siblings_and_ignores_quoted_module_text() {
        let files = [
            ("dist/main.js", "import './broken.js'; import './other.js';"),
            ("dist/broken.js", "export const = 1;"),
            (
                "dist/other.js",
                r#"const example = "import './unused.js'"; eval("import('./nested.js')");"#,
            ),
        ];
        let plan = inventory(Some("dist/main.js"), &files, vec![]).unwrap();
        assert_eq!(plan.modules.len(), 3);
        assert_eq!(plan.requests.len(), 2);
        assert_eq!(plan.blockers.len(), 2);
        assert_eq!(plan.blockers[0].code, "JS_SYNTAX");
        assert_eq!(plan.blockers[1].code, "JS_DYNAMIC");
        assert!(
            plan.blockers[1]
                .message
                .contains("dist/main.js -> dist/other.js")
        );
    }

    #[test]
    fn oversized_blocker_lists_fail_before_duplicating_unbounded_chains() {
        let js = "import './absent.js';".repeat(257);
        let errors = inventory(Some("dist/main.js"), &[("dist/main.js", &js)], vec![]).unwrap_err();
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code, "JS_LOAD_LIMIT");
    }
}
