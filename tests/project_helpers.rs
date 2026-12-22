mod project_support;

use leaner::project::{
    EdgeKind, EmitMode, FileKind, LoadKind, ProjectCompiler, ProjectSnapshot, SnapshotRequest,
    TranslationTarget,
};
use project_support::{capture_pair, compiler};
use std::{fs, path::Path};

const DECORATED: &str = "function deco(...args: any[]): void {} @deco export class C {}";
const PLAIN: &str = "export function invert(x: unknown) { return !x; }";
const PKG: &str = "node_modules/tslib/package.json";
const DECL: &str = "node_modules/tslib/index.d.ts";
const RUNTIME: &str = "node_modules/tslib/runtime.js";
const METADATA: &str = r#"{"name":"tslib","version":"0.0.0","type":"module","exports":{".":{"types":"./index.d.ts","import":"./runtime.js"}}}"#;

fn request(driver: &ProjectCompiler, root: &Path, source: &str) -> SnapshotRequest {
    fs::create_dir_all(root.join("node_modules/tslib")).unwrap();
    fs::write(root.join("main.ts"), source).unwrap();
    fs::write(root.join("package.json"), r#"{"type":"module"}"#).unwrap();
    fs::write(root.join(PKG), METADATA).unwrap();
    fs::write(root.join(DECL), "export declare function __esDecorate(...args: any[]): void;\nexport declare function __runInitializers(...args: any[]): any;\n").unwrap();
    SnapshotRequest {
        files: vec![
            ("main.ts".into(), FileKind::Module),
            ("package.json".into(), FileKind::Package),
            (PKG.into(), FileKind::Package),
            (DECL.into(), FileKind::Declaration),
        ],
        probes: vec![(RUNTIME.into(), FileKind::Module)],
        entry: "main.ts".into(),
        roots: vec!["main.ts".into()],
        edges: vec![],
        aliases: vec![],
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        tools: driver.tools().clone(),
    }
}

#[test]
fn helper_declaration_and_runtime_resolution_are_independent() {
    let driver = compiler();
    for source in [PLAIN, DECORATED] {
        let dir = tempfile::tempdir().unwrap();
        let plan = request(&driver, dir.path(), source);
        let snapshot = ProjectSnapshot::capture(dir.path(), &plan, &"1".repeat(64)).unwrap();
        let (build, graph) = driver
            .inventory(&snapshot, EmitMode::ImportHelpers)
            .unwrap();
        assert!(build.bundle.blockers.is_empty());
        assert!(build.facts.diagnostics.is_empty());
        assert!(snapshot.payload().edges.is_empty());
        let [lookup] = build.facts.edges.as_slice() else {
            panic!("expected synthetic lookup")
        };
        assert!(matches!(lookup.kind, EdgeKind::Helper));
        assert_eq!(lookup.to.as_deref(), Some(DECL));
        assert_eq!(String::from_utf16(&lookup.specifier).unwrap(), "tslib");
        assert_eq!(graph.modules.len(), 1);
        if source == PLAIN {
            assert!(graph.is_closed());
            assert!(graph.requests.is_empty());
        } else {
            let [load] = graph.requests.as_slice() else {
                panic!("expected emitted helper import")
            };
            assert!(!graph.is_closed());
            assert_eq!(load.kind, LoadKind::Import);
            assert_eq!(load.importer, "dist/main.js");
            assert_eq!(load.specifier.as_deref(), Some("tslib"));
            assert_eq!(load.resolved, None);
            assert!(
                graph
                    .blockers
                    .iter()
                    .any(|d| d.message.contains("tslib") && d.message.contains("dist/main.js"))
            );
            assert!(
                driver
                    .manifest_artifact(
                        &snapshot,
                        EmitMode::ImportHelpers,
                        &Default::default(),
                        TranslationTarget::Heap,
                        &"2".repeat(64)
                    )
                    .is_err()
            );
        }
    }
}

#[test]
fn helper_resolution_never_falls_back_to_an_ambient_package() {
    let driver = compiler();
    let snapshot = capture_pair(
        driver.tools().clone(),
        "import { f } from './dep.js'; export function g(x: boolean) { return f(x); }",
        "export function f(x: boolean) { return !x; }",
    );
    let err = driver
        .check(&snapshot, EmitMode::ImportHelpers)
        .unwrap_err();
    assert!(err.to_string().contains("tslib package metadata"), "{err}");
}
