//! One fixed package location and a deliberately small ES import profile.
//! Declaration resolution still belongs to TypeScript. Nothing here consults
//! the live filesystem, the package manager or the host's module search path.
use super::{EmitMode, FileKind, ProjectSnapshot, valid_path};
use crate::javascript::link::ImportMapping;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

const METADATA: &str = "node_modules/tslib/package.json";

/// The selected package metadata and ES entry. Its executable digest lives
/// in the load plan's module list, independently of the declaration file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct HelperPackage {
    /// Root package.json, which supplies the ES module scope of dist/.
    pub project_digest: String,
    /// Closer package scopes and package locations that must stay absent.
    pub absent: BTreeSet<String>,
    pub path: String,
    pub digest: String,
    pub version: String,
    pub condition: String,
    pub target: String,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Package {
    name: String,
    version: String,
    #[serde(rename = "type")]
    kind: String,
    exports: Exports,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Exports {
    #[serde(rename = ".")]
    root: Conditions,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Conditions {
    types: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    import: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    default: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    require: Option<String>,
}

// The root cannot use a package self-reference to redirect "tslib".
// Other project fields are opaque, but their bytes still bind the scope.
fn module_scope(bytes: &[u8]) -> bool {
    #[derive(Deserialize)]
    struct Scope {
        #[serde(rename = "type")]
        kind: String,
        name: Option<String>,
    }
    bytes.iter().find(|b| !b.is_ascii_whitespace()) == Some(&b'{')
        && serde_json::from_slice::<Scope>(bytes)
            .is_ok_and(|scope| scope.kind == "module" && scope.name.as_deref() != Some("tslib"))
}

fn component(target: &str, suffix: &str) -> Option<String> {
    let file = target.strip_prefix("./")?;
    let path = format!("node_modules/tslib/{file}");
    (!file.contains('/') && file.ends_with(suffix) && valid_path(&path)).then_some(path)
}

fn selection(bytes: &[u8]) -> Option<(String, &'static str, String)> {
    // The typed reader rejects duplicate keys. Comparing shapes also rejects
    // positional structs and explicit nulls in optional fields.
    let pkg: Package = serde_json::from_slice(bytes).ok()?;
    if pkg.name != "tslib"
        || pkg.kind != "module"
        || pkg.version.is_empty()
        || pkg.version.len() > 128
        || !pkg
            .version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b".-+".contains(&b))
        || serde_json::to_value(&pkg).ok()?
            != serde_json::from_slice::<serde_json::Value>(bytes).ok()?
    {
        return None;
    }
    let root = pkg.exports.root;
    if root.types != "./index.d.ts" {
        return None;
    }
    if let Some(require) = root.require {
        component(&require, ".cjs")?;
    }
    // Allow exactly one applicable branch, so key order cannot silently
    // change the decision. The inactive CommonJS target is never loaded.
    let (condition, file) = match (root.import, root.default) {
        (Some(file), None) => ("import", file),
        (None, Some(file)) => ("default", file),
        _ => return None,
    };
    Some((pkg.version, condition, component(&file, ".js")?))
}

impl HelperPackage {
    pub(super) fn select(snapshot: &ProjectSnapshot, mode: EmitMode) -> Option<Self> {
        if mode != EmitMode::ImportHelpers {
            return None;
        }
        let package = |path: &str| {
            snapshot
                .payload()
                .files
                .iter()
                .find(|f| f.path == path && f.kind == FileKind::Package)
        };
        let project = package("package.json")?;
        if !module_scope(&project.bytes) {
            return None;
        }
        let file = package(METADATA)?;
        let (version, condition, target) = selection(&file.bytes)?;
        Some(Self {
            project_digest: project.digest.clone(),
            absent: BTreeSet::new(),
            path: file.path.clone(),
            digest: file.digest.clone(),
            version,
            condition: condition.into(),
            target,
        })
    }

    /// Only emitted static requests select this profile. Every reachable
    /// project module needs the root's ES module scope, even a leaf that
    /// imports nothing. Only actual helper importers search for tslib.
    pub(super) fn requested_by<'a>(
        mut self,
        modules: impl Iterator<Item = &'a str>,
        requests: impl Iterator<Item = (&'a str, &'a str)>,
    ) -> Option<Self> {
        let mut importers = requests
            .filter_map(|(path, spec)| (spec == "tslib").then_some(path))
            .peekable();
        importers.peek()?;
        let scopes = modules.map(|path| (path, "package.json"));
        let searches = importers.map(|path| (path, "node_modules/tslib"));
        for (mut path, name) in scopes.chain(searches) {
            if path == self.target {
                continue; // The helper has its own captured scope and exports.
            }
            while let Some((dir, _)) = path.rsplit_once('/') {
                if !self.absent.insert(format!("{dir}/{name}")) {
                    break; // All parents for this kind of lookup are recorded.
                }
                path = dir;
            }
        }
        Some(self)
    }

    pub(super) fn mapping(&self) -> ImportMapping<'_> {
        ImportMapping {
            specifier: "tslib",
            target: &self.target,
        }
    }

    pub(super) fn implementation<'a>(
        &self,
        snapshot: &'a ProjectSnapshot,
    ) -> Option<(&'a str, &'a str)> {
        let file = snapshot
            .payload()
            .files
            .iter()
            .find(|f| f.path == self.target && f.kind == FileKind::Module)?;
        Some((&file.path, std::str::from_utf8(&file.bytes).ok()?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_scope_is_an_es_module_without_a_helper_self_reference() {
        assert!(module_scope(
            br#" {"type":"module","name":"app","other":{}}"#
        ));
        for invalid in [
            r#"{"type":"commonjs"}"#,
            r#"{"type":"module","name":"tslib","exports":"./local.js"}"#,
            r#"{"type":"module","name":"other","name":"tslib"}"#,
            r#"{"type":"commonjs","type":"module"}"#,
            r#"["module","other"]"#,
        ] {
            assert!(!module_scope(invalid.as_bytes()), "{invalid}");
        }
    }

    #[test]
    fn collect_intervening_package_paths_only_for_real_helper_requests() {
        let package = HelperPackage {
            project_digest: "1".repeat(64),
            path: METADATA.into(),
            digest: "2".repeat(64),
            version: "1".into(),
            condition: "import".into(),
            target: "node_modules/tslib/runtime.js".into(),
            absent: BTreeSet::new(),
        };
        let unused = ("dist/other/app.js", "./dep.js");
        let modules = [
            "dist/main.js",
            "dist/lib/app.js",
            "dist/other/app.js",
            "dist/other/inner/leaf.js",
            "node_modules/tslib/runtime.js",
        ];
        assert!(
            package
                .clone()
                .requested_by(modules.into_iter(), [unused].into_iter())
                .is_none()
        );
        let nested = ("dist/lib/app.js", "tslib");
        let bound = package
            .requested_by(
                modules.into_iter(),
                [
                    nested,
                    unused,
                    ("dist/main.js", "tslib"),
                    nested,
                    ("node_modules/tslib/runtime.js", "tslib"),
                ]
                .into_iter(),
            )
            .unwrap();
        assert_eq!(
            bound.absent.into_iter().collect::<Vec<_>>(),
            [
                "dist/lib/node_modules/tslib",
                "dist/lib/package.json",
                "dist/node_modules/tslib",
                "dist/other/inner/package.json",
                "dist/other/package.json",
                "dist/package.json",
            ]
        );
    }

    #[test]
    fn accept_only_unambiguous_explicit_module_targets() {
        let package = r#"{"name":"tslib","version":"1","type":"module","exports":{".":{"types":"./index.d.ts","require":"./unused.cjs","import":"./module.js"}}}"#;
        let selected = selection(package.as_bytes()).unwrap();
        assert_eq!(selected.1, "import");
        assert_eq!(selected.2, "node_modules/tslib/module.js");
        for invalid in [
            package.replace("tslib", "elsewhere"),
            package.replace("index.d.ts", "unrelated.d.ts"),
            package.replace(r#""import":"#, r#""default":"./other.js","import":"#),
            package.replace(r#""import":"#, r#""import":"./other.js","import":"#),
            package.replace(r#""import":"#, r#""default":null,"import":"#),
            package.replace("import", "browser"),
            package.replace("./module.js", "./module.cjs"),
            package.replace("./module.js", "./../escape.js"),
            package.replace("./module.js", "./sub/module.js"),
            package.replace("./module.js", "./encoded%2Fmodule.js"),
            package.replace("./module.js", "./NUL.js"),
        ] {
            assert!(selection(invalid.as_bytes()).is_none(), "{invalid}");
        }
    }
}
