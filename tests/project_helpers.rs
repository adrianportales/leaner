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

// A local load fixture with the requested export names, without a claim
// about the real tslib implementation or decorator behavior.
const BODY: &str =
    "export function __esDecorate() {} export function __runInitializers() { return 0; }";

#[test]
fn a_captured_helper_module_participates_in_lowering_and_freshness() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    let driver = compiler();
    let source = tempfile::tempdir().unwrap();
    let root = source.path();
    let plan = request(&driver, root, DECORATED);
    fs::write(root.join(RUNTIME), BODY).unwrap();
    let capture = || ProjectSnapshot::capture(root, &plan, &"1".repeat(64)).unwrap();
    let options = leaner::CompileOptions::default();
    let mode = EmitMode::ImportHelpers;
    let target = TranslationTarget::Heap;
    let translate = |snapshot: &ProjectSnapshot| {
        driver
            .manifest_artifact(snapshot, mode, &options, target, &"2".repeat(64))
            .unwrap()
    };
    let snapshot = capture();
    let (build, graph) = driver.inventory(&snapshot, mode).unwrap();
    assert!(graph.is_closed(), "{:?}", graph.blockers);
    assert_eq!(graph.requests.len(), 1);
    assert_eq!(graph.requests[0].resolved.as_deref(), Some(RUNTIME));
    assert_eq!(graph.modules[1].path, RUNTIME);
    assert_eq!(
        graph.modules[1].sha256,
        format!("{:x}", Sha256::digest(BODY))
    );
    assert_eq!(build.load_plan(&snapshot).unwrap(), graph);
    let artifact = translate(&snapshot);
    let compact = build
        .translation_artifact(&snapshot, &options, target)
        .unwrap();
    let manifest: Value = serde_json::from_slice(artifact.bytes()).unwrap();
    let load = &manifest["payload"]["loadPlan"]["payload"];
    assert_eq!(load["modules"], json!(graph.modules));
    assert_eq!(load["policy"]["conditions"], json!(["import"]));
    assert_eq!(load["policy"]["helper"]["path"], PKG);
    assert_eq!(
        load["policy"]["helper"]["projectDigest"],
        format!("{:x}", Sha256::digest(r#"{"type":"module"}"#))
    );
    assert_eq!(
        load["policy"]["helper"]["absent"],
        json!(["dist/node_modules/tslib", "dist/package.json"])
    );
    assert_eq!(load["policy"]["helper"]["condition"], "import");
    assert_eq!(
        load["policy"]["helper"]["digest"],
        format!("{:x}", Sha256::digest(METADATA))
    );
    assert_eq!(load["policy"]["helper"]["target"], RUNTIME);
    assert_eq!(load["requests"][0]["specifier"], "tslib");
    assert_eq!(load["requests"][0]["resolved"], RUNTIME);
    assert_eq!(
        manifest["payload"]["materials"]["compilerEdges"][0]["to"],
        DECL
    );

    let out = tempfile::tempdir().unwrap();
    let output = out.path();
    artifact.stage(output).unwrap().publish().unwrap();
    fs::create_dir(root.join("dist")).unwrap();
    let main = build
        .bundle
        .outputs
        .iter()
        .find(|o| o.path == "dist/main.js")
        .unwrap();
    fs::write(root.join("dist/main.js"), &main.bytes).unwrap();
    for checked in [&artifact, &compact] {
        checked.verify_deployment(root).unwrap();
        fs::write(root.join(RUNTIME), BODY.replace("0", "1")).unwrap();
        assert!(checked.verify_deployment(root).is_err());
        fs::write(root.join(RUNTIME), BODY).unwrap();
        fs::write(root.join(PKG), METADATA.replace("import", "default")).unwrap();
        assert!(checked.verify_deployment(root).is_err());
        fs::write(root.join(PKG), METADATA).unwrap();
        // No source recapture here. Deployment has its own package scope.
        fs::write(
            root.join("package.json"),
            r#"{"type":"module","name":"tslib","exports":"./other.js"}"#,
        )
        .unwrap();
        assert_eq!(
            checked.verify_deployment(root).unwrap_err().kind(),
            std::io::ErrorKind::InvalidData
        );
        fs::write(root.join("package.json"), r#"{"type":"module"}"#).unwrap();
        let shadow = root.join("dist/node_modules/tslib");
        fs::create_dir_all(&shadow).unwrap();
        // Even an empty, closer package directory is outside the profile.
        assert_eq!(
            checked.verify_deployment(root).unwrap_err().kind(),
            std::io::ErrorKind::InvalidData
        );
        fs::remove_dir(&shadow).unwrap();
        checked.verify_deployment(root).unwrap();
    }
    fs::write(root.join(RUNTIME), BODY.replace("0", "1")).unwrap();
    let changed = translate(&capture());
    assert_ne!(artifact.digest(), changed.digest());
    assert!(changed.verify(output).is_err());
    fs::write(root.join(RUNTIME), BODY).unwrap();
    fs::write(root.join(PKG), METADATA.replace("import", "default")).unwrap();
    let other_condition = translate(&capture());
    let other: Value = serde_json::from_slice(other_condition.bytes()).unwrap();
    let other_load = &other["payload"]["loadPlan"]["payload"];
    assert_eq!(load["modules"], other_load["modules"]);
    assert_eq!(other_load["policy"]["helper"]["condition"], "default");
    assert_ne!(other_condition.digest(), artifact.digest());
    assert!(other_condition.verify(output).is_err());
    artifact.verify(output).unwrap();
    fs::write(root.join(PKG), METADATA).unwrap();
    assert_eq!(translate(&capture()).bytes(), artifact.bytes());
}

#[test]
fn only_the_explicit_helper_profile_binds_the_bare_request() {
    let files = [
        (
            "dist/main.js",
            "import 'tslib'; export function read() { return 0; }",
        ),
        (RUNTIME, BODY),
    ];
    for compile in [
        leaner::compile_javascript_modules,
        leaner::compile_javascript_heap_modules,
    ] {
        let errors = compile("dist/main.js", &files, &Default::default()).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.code == "JS_LINK" && e.message.contains("tslib"))
        );
    }
}

#[test]
fn unsupported_conditions_and_missing_transitive_helper_code_keep_the_chain() {
    let driver = compiler();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let plan = request(&driver, root, DECORATED);
    let inventory = || {
        let snapshot = ProjectSnapshot::capture(root, &plan, &"1".repeat(64)).unwrap();
        driver
            .inventory(&snapshot, EmitMode::ImportHelpers)
            .unwrap()
            .1
    };
    fs::write(root.join(RUNTIME), BODY).unwrap();
    fs::write(root.join(PKG), METADATA.replace("import", "browser")).unwrap();
    let invalid = inventory();
    assert!(!invalid.is_closed());
    assert_eq!(invalid.requests[0].resolved, None);
    assert!(invalid.blockers.iter().any(|d| d.message.contains("tslib")));
    fs::write(root.join(PKG), METADATA).unwrap();
    fs::write(root.join(RUNTIME), format!("import './hidden.js'; {BODY}")).unwrap();
    // An ambient sibling is not a captured runtime module.
    fs::write(root.join("node_modules/tslib/hidden.js"), "export {};").unwrap();
    let nested = inventory();
    assert!(!nested.is_closed());
    assert_eq!(nested.requests.len(), 2);
    assert_eq!(nested.requests[1].resolved, None);
    assert!(nested.blockers.iter().any(|d| {
        d.file_name == RUNTIME
            && d.message.contains("./hidden.js")
            && d.message
                .contains("dist/main.js -> node_modules/tslib/runtime.js")
    }));
}

#[test]
fn certification_uses_emitted_imports_even_when_the_compiler_always_looks_up_tslib() {
    let driver = compiler();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let plan = request(&driver, root, PLAIN);
    fs::write(root.join(RUNTIME), BODY).unwrap();
    let snapshot = || ProjectSnapshot::capture(root, &plan, &"1".repeat(64)).unwrap();
    let candidate = |input: &ProjectSnapshot| {
        driver.certificate_candidate(
            input,
            EmitMode::ImportHelpers,
            &Default::default(),
            &"2".repeat(64),
        )
    };
    let plain = candidate(&snapshot()).unwrap();
    assert_eq!(plain.export, "invert");
    let document: serde_json::Value = serde_json::from_slice(plain.translation.bytes()).unwrap();
    let load = &document["payload"]["loadPlan"]["payload"];
    assert_eq!(load["requests"], serde_json::json!([]));
    assert!(load["policy"].get("helper").is_none());
    assert_eq!(load["modules"].as_array().unwrap().len(), 1);
    assert_eq!(
        document["payload"]["materials"]["compilerEdges"][0]["to"],
        DECL
    );

    fs::write(root.join("main.ts"), DECORATED).unwrap();
    let input = snapshot();
    let (_, graph) = driver.inventory(&input, EmitMode::ImportHelpers).unwrap();
    assert!(graph.is_closed());
    assert_eq!(graph.helper.unwrap().target, RUNTIME);
    assert!(candidate(&input).is_err());
}
