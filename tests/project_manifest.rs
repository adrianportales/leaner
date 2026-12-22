mod project_support;

use leaner::project::{
    EmitMode, FileKind, ProjectSnapshot, SnapshotRequest, Toolchain, TranslationTarget,
};
use project_support::{capture_pair, compiler};
use std::fs;

#[test]
fn manifest_binds_the_checked_emit_graph_and_exact_lean_import_closure() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    let sha = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
    let compiler = compiler();
    let producer = "a".repeat(64);
    let main = "import { f } from './dep.js'; export function g(n: boolean) { return f(n); }";
    let dep = "export function f(n: boolean) { return !n; }";
    let snapshot = capture_pair(compiler.tools().clone(), main, dep);
    let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
    let options = leaner::CompileOptions::default();
    let target = TranslationTarget::JavaScript;
    let artifact = compiler
        .manifest_artifact(&snapshot, EmitMode::Standard, &options, target, &producer)
        .unwrap();
    let manifest: Value = serde_json::from_slice(artifact.bytes()).unwrap();
    assert_eq!(artifact.bytes(), serde_json::to_vec(&manifest).unwrap());
    assert_eq!(artifact.digest(), sha(artifact.bytes()));
    let frame = |value: &Value, family: &str| {
        let payload = serde_json::to_vec(&value["payload"]).unwrap();
        assert_eq!(value["digest"], sha(&payload));
        assert_eq!(value["length"], payload.len().to_string());
        assert_eq!(value["family"], family);
        assert_eq!(value["major"], "1");
        assert_eq!(value["minor"], "0");
        assert_eq!(value["producer"], producer);
    };
    frame(&manifest, "ArtifactManifest");
    let payload = &manifest["payload"];
    let plan = &payload["loadPlan"];
    frame(plan, "LoadPlan");
    assert_eq!(manifest["request"], plan["request"]);
    assert_eq!(plan["payload"]["policy"]["dynamic"], "reject");
    assert_eq!(plan["payload"]["runtimePaths"], json!([]));
    assert_eq!(plan["payload"]["policy"]["conditions"], json!([]));
    assert_eq!(
        payload["request"]["policy"],
        sha(&serde_json::to_vec(&plan["payload"]["policy"]).unwrap())
    );
    assert_eq!(
        manifest["request"],
        sha(format!(
            "ProjectTranslationRequest/1.0\n{producer}\n{}",
            sha(&serde_json::to_vec(&payload["request"]).unwrap())
        )
        .as_bytes())
    );
    assert_eq!(
        plan["dependencies"],
        json!([
            snapshot.request_digest(),
            build.bundle_digest,
            payload["parser"]["acorn"],
            payload["parser"]["adapter"]
        ])
    );

    assert_eq!(payload["request"]["entry"], "main.ts");
    assert_eq!(payload["request"]["target"], "javaScript");
    assert_eq!(payload["request"]["disposition"], "translate");
    assert_eq!(payload["evidence"]["certification"], "notRequested");
    assert_eq!(payload["materials"]["snapshot"], snapshot.request_digest());
    assert_eq!(payload["materials"]["compilerRequest"], build.request);
    assert_eq!(payload["materials"]["facts"], build.facts_digest);
    assert_eq!(payload["materials"]["bundle"], build.bundle_digest);
    assert_eq!(payload["origins"], json!(build.bundle.origins));
    assert_eq!(payload["materials"]["writes"].as_array().unwrap().len(), 8);
    assert_eq!(plan["payload"]["entry"], "dist/main.js");
    assert_eq!(plan["payload"]["requests"][0]["kind"], "import");
    assert_eq!(plan["payload"]["requests"][0]["resolved"], "dist/dep.js");
    assert!(plan["payload"]["requests"][0]["start"].is_string());
    assert_eq!(plan["payload"]["modules"].as_array().unwrap().len(), 2);
    let linked = build.translate_javascript(&snapshot, &options).unwrap();
    assert_eq!(plan["payload"]["modules"], json!(linked.executable.modules));
    let lean = &payload["lean"];
    assert_eq!(lean["digest"], linked.lean_digest);
    assert_eq!(lean["code"], linked.executable.code);
    let imports = lean["imports"].as_array().unwrap();
    assert!(
        imports
            .iter()
            .any(|i| i["path"] == "Leaner/Source/Local.lean"
                && i["digest"] == sha(include_bytes!("../Leaner/Source/Local.lean")))
    );
    assert!(
        !imports
            .iter()
            .any(|i| i["path"] == "Leaner/Source/Heap.lean")
    );
    assert_eq!(
        manifest["dependencies"],
        json!([
            snapshot.request_digest(),
            build.facts_digest,
            build.bundle_digest,
            plan["digest"],
            linked.lean_digest
        ])
    );
    assert!(
        compiler
            .manifest_artifact(
                &snapshot,
                EmitMode::Standard,
                &options,
                target,
                "bad producer"
            )
            .is_err()
    );
}

#[test]
fn map_only_changes_invalidate_the_manifest_without_changing_the_lean_program() {
    let compiler = compiler();
    let dep = "export function f(n: boolean) { return !n; }";
    let main = "import { f } from './dep.js'; export function g(n: boolean) { return f(n); }";
    let capture = |source: &str| {
        let s = capture_pair(compiler.tools().clone(), source, dep);
        compiler
            .manifest_artifact(
                &s,
                EmitMode::Standard,
                &Default::default(),
                TranslationTarget::Heap,
                &"a".repeat(64),
            )
            .unwrap()
    };
    let a = capture(main);
    let b = capture(&format!("\n\n{main}"));
    let again = capture(main);
    assert_eq!(a.bytes(), again.bytes());
    assert_ne!(a.digest(), b.digest());
    let payload = |artifact: &leaner::project::TranslationArtifact| {
        serde_json::from_slice::<serde_json::Value>(artifact.bytes()).unwrap()["payload"].take()
    };
    let (old, changed) = (payload(&a), payload(&b));
    let digest = |value: &serde_json::Value, path| {
        value["materials"]["writes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|w| w["path"] == path)
            .unwrap()["digest"]
            .clone()
    };
    assert_ne!(
        digest(&old, "dist/main.js.map"),
        digest(&changed, "dist/main.js.map")
    );
    assert_eq!(
        digest(&old, "dist/main.js"),
        digest(&changed, "dist/main.js")
    );
    assert_eq!(old["loadPlan"]["payload"], changed["loadPlan"]["payload"]);
    assert_eq!(old["lean"], changed["lean"]);
    let dir = tempfile::tempdir().unwrap();
    a.stage(dir.path()).unwrap().publish().unwrap();
    again.verify(dir.path()).unwrap();
    assert!(b.verify(dir.path()).is_err());
}

fn single_module(tools: Toolchain) -> SnapshotRequest {
    SnapshotRequest {
        files: vec![("main.ts".into(), FileKind::Module)],
        probes: vec![],
        entry: "main.ts".into(),
        roots: vec!["main.ts".into()],
        edges: vec![],
        aliases: vec![],
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        tools,
    }
}

#[test]
fn manifest_binds_negative_probes_and_package_bytes_without_loading_packages() {
    let compiler = compiler();
    let dir = tempfile::tempdir().unwrap();
    let mut request = single_module(compiler.tools().clone());
    request
        .probes
        .push(("lib/package.json".into(), FileKind::Package));
    fs::write(
        dir.path().join("main.ts"),
        "export function ok(x: boolean) { return !x; }",
    )
    .unwrap();
    fs::create_dir(dir.path().join("lib")).unwrap();
    let package = dir.path().join("lib/package.json");
    let make = || {
        let snapshot = ProjectSnapshot::capture(dir.path(), &request, &"b".repeat(64)).unwrap();
        let artifact = compiler
            .manifest_artifact(
                &snapshot,
                EmitMode::Standard,
                &Default::default(),
                TranslationTarget::JavaScript,
                &"c".repeat(64),
            )
            .unwrap();
        serde_json::from_slice::<serde_json::Value>(artifact.bytes()).unwrap()
    };
    let missing = make();
    fs::write(&package, r#"{"exports":{"import":"./a.js"}}"#).unwrap();
    let present = make();
    fs::write(&package, r#"{"exports":{"default":"./a.js"}}"#).unwrap();
    let changed = make();
    assert_eq!(
        missing["payload"]["materials"]["probes"][0]["state"],
        "missing"
    );
    assert_eq!(
        present["payload"]["materials"]["probes"][0]["state"],
        "present"
    );
    assert_ne!(missing["digest"], present["digest"]);
    assert_ne!(present["digest"], changed["digest"]);
    for artifact in [present, changed] {
        assert_eq!(artifact["payload"]["lean"], missing["payload"]["lean"]);
        assert_eq!(
            artifact["payload"]["loadPlan"]["payload"],
            missing["payload"]["loadPlan"]["payload"]
        );
    }
}

#[test]
fn manifest_keeps_inline_helper_origins_distinct_from_module_requests() {
    let compiler = compiler();
    let dir = tempfile::tempdir().unwrap();
    let request = single_module(compiler.tools().clone());
    let source = "function deco(...args: any[]): void {} @deco export class C {}";
    fs::write(dir.path().join("main.ts"), source).unwrap();
    let snapshot = ProjectSnapshot::capture(dir.path(), &request, &"c".repeat(64)).unwrap();
    let artifact = compiler
        .manifest_artifact(
            &snapshot,
            EmitMode::Standard,
            &Default::default(),
            TranslationTarget::Heap,
            &"d".repeat(64),
        )
        .unwrap();
    let manifest: serde_json::Value = serde_json::from_slice(artifact.bytes()).unwrap();
    let payload = &manifest["payload"];
    assert!(
        payload["loadPlan"]["payload"]["requests"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    let helpers = payload["origins"][0]["helpers"].as_array().unwrap();
    assert!(
        helpers
            .iter()
            .any(|h| h["binding"] == "__esDecorate" && h["digest"].as_str().unwrap().len() == 64)
    );
    assert!(helpers.iter().any(|h| h["binding"] == "__runInitializers"));
}

#[test]
fn manifest_refuses_dynamic_sites_and_unchecked_sources() {
    let compiler = compiler();
    let dir = tempfile::tempdir().unwrap();
    let request = single_module(compiler.tools().clone());
    fs::write(
        dir.path().join("main.ts"),
        "export const answer = eval('1 + 2');",
    )
    .unwrap();
    let snapshot = ProjectSnapshot::capture(dir.path(), &request, &"c".repeat(64)).unwrap();
    for (mode, expected) in [
        (EmitMode::Standard, "JS_DYNAMIC"),
        (EmitMode::Unchecked, "JS_PROJECT"),
    ] {
        let errors = compiler
            .manifest_artifact(
                &snapshot,
                mode,
                &Default::default(),
                TranslationTarget::Heap,
                &"d".repeat(64),
            )
            .err()
            .unwrap();
        assert_eq!(errors[0].code, expected);
    }
}
