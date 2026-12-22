//! One fixed package location and a deliberately small ES import profile.
//! Declaration resolution still belongs to TypeScript. Nothing here consults
//! the live filesystem, the package manager or the host's module search path.
use super::{EmitMode, FileKind, ProjectSnapshot, valid_path};
use crate::javascript::link::ImportMapping;
use serde::{Deserialize, Serialize};

const METADATA: &str = "node_modules/tslib/package.json";

/// The selected package metadata and ES entry. Its executable digest lives
/// in the load plan's module list, independently of the declaration file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct HelperPackage {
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
        let file = snapshot
            .payload()
            .files
            .iter()
            .find(|f| f.path == METADATA && f.kind == FileKind::Package)?;
        let (version, condition, target) = selection(&file.bytes)?;
        Some(Self {
            path: file.path.clone(),
            digest: file.digest.clone(),
            version,
            condition: condition.into(),
            target,
        })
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
