//! One fixed package location and a deliberately small ES import profile.
//! Declaration resolution still belongs to TypeScript. Nothing here consults
//! the live filesystem, the package manager or the host's module search path.
use super::{EmitMode, FileKind, ProjectSnapshot, valid_path};
use crate::javascript::link::ImportMapping;
use serde::de::{MapAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Package {
    name: String,
    version: String,
    #[serde(rename = "type")]
    kind: String,
    exports: Exports,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exports {
    #[serde(rename = ".", deserialize_with = "ordered_conditions")]
    root: Vec<(String, String)>,
}

// Reading this object through serde_json::Value would sort its keys.
// The ES loader examines conditions in the order they occur in the file.
fn ordered_conditions<'de, D: Deserializer<'de>>(
    input: D,
) -> Result<Vec<(String, String)>, D::Error> {
    struct Conditions;
    impl<'de> Visitor<'de> for Conditions {
        type Value = Vec<(String, String)>;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a flat helper export condition map")
        }

        fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Self::Value, M::Error> {
            let mut entries = Vec::new();
            while let Some(entry) = map.next_entry()? {
                if entries.len() == 4 {
                    return Err(serde::de::Error::custom("too many helper conditions"));
                }
                entries.push(entry);
            }
            Ok(entries)
        }
    }
    input.deserialize_map(Conditions)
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

fn selection(bytes: &[u8]) -> Option<(String, String, String)> {
    // Require named objects even though Serde also accepts positional structs.
    // Deserialize from the raw bytes again to retain key order and duplicates.
    if !serde_json::from_slice::<serde_json::Value>(bytes).ok()?["exports"]["."].is_object() {
        return None;
    }
    let pkg: Package = serde_json::from_slice(bytes).ok()?;
    if pkg.name != "tslib"
        || pkg.kind != "module"
        || pkg.version.is_empty()
        || pkg.version.len() > 128
        || !pkg
            .version
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b".-+".contains(&b))
    {
        return None;
    }
    let mut selected = None;
    let mut seen = BTreeSet::new();
    for (name, file) in &pkg.exports.root {
        if !seen.insert(name.as_str()) {
            return None;
        }
        match name.as_str() {
            "types" if file == "./index.d.ts" => {}
            "require" => {
                component(file, ".cjs")?;
            }
            "import" | "default" => {
                // A match selects the file once. Later branches still have
                // to satisfy the package profile, even when never loaded.
                let target = component(file, ".js")?;
                selected.get_or_insert((name.clone(), target));
            }
            _ => return None,
        }
    }
    if !seen.contains("types") {
        return None;
    }
    let (condition, target) = selected?;
    Some((pkg.version, condition, target))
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
            condition,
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
    fn select_first_applicable_condition_in_package_order() {
        let package = |keys: &str| {
            format!(
                r#"{{"name":"tslib","version":"1","type":"module","exports":{{".":{{"types":"./index.d.ts","require":"./unused.cjs",{keys}}}}}}}"#
            )
        };
        for (keys, condition, file) in [
            (r#""import":"./a.js","default":"./b.js""#, "import", "a.js"),
            (r#""default":"./b.js","import":"./a.js""#, "default", "b.js"),
            (
                r#""\u0069mport":"./a.js","default":"./b.js""#,
                "import",
                "a.js",
            ),
        ] {
            let selected = selection(package(keys).as_bytes()).unwrap();
            assert_eq!(selected.1, condition);
            assert_eq!(selected.2, format!("node_modules/tslib/{file}"));
        }
        // A match must not hide malformed or unmodelled branches.
        for keys in [
            r#""import":"./a.js","default":"./../b.js""#,
            r#""default":"./b.js","import":"./other.cjs""#,
            r#""import":"./a.js","\u0069mport":"./b.js""#,
            r#""default":"./a.js","node":"./x.js""#,
            r#""default":"./a.js","require":"./later.cjs""#,
            r#""default":"./a.js","types":"./index.d.ts""#,
            r#""import":"./a.js","default":{"node":"./x.js"}"#,
        ] {
            assert!(selection(package(keys).as_bytes()).is_none(), "{keys}");
        }
    }

    #[test]
    fn accept_only_explicit_module_targets() {
        let package = r#"{"name":"tslib","version":"1","type":"module","exports":{".":{"types":"./index.d.ts","require":"./unused.cjs","import":"./module.js"}}}"#;
        let selected = selection(package.as_bytes()).unwrap();
        assert_eq!(selected.1, "import");
        assert_eq!(selected.2, "node_modules/tslib/module.js");
        for invalid in [
            r#"["tslib","1","module",{".":{"types":"./index.d.ts","import":"./module.js"}}]"#.into(),
            r#"{"name":"tslib","version":"1","type":"module","exports":[{"types":"./index.d.ts","import":"./module.js"}]}"#.into(),
            package.replace("tslib", "elsewhere"),
            package.replace("index.d.ts", "unrelated.d.ts"),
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
