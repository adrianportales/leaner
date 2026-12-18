use leaner::project::{
    Edge, EmitMode, FileKind, ProjectCompiler, ProjectSnapshot, SnapshotRequest, Toolchain,
};
use std::{fs, path::Path, process::Command};

fn compiler() -> ProjectCompiler {
    let node = Command::new("node")
        .args(["-p", "process.execPath"])
        .output()
        .unwrap();
    assert!(node.status.success());
    let node = String::from_utf8(node.stdout).unwrap();
    let package = Path::new(env!("CARGO_MANIFEST_DIR")).join("node_modules/typescript");
    ProjectCompiler::new(Path::new(node.trim()), &package).unwrap()
}

fn capture(tools: Toolchain, dependency: &str) -> ProjectSnapshot {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("dep.ts"), dependency).unwrap();
    fs::write(
        root.join("main.ts"),
        "import { Flag } from \"./dep.js\";\nexport const flags = [Flag.Zero, Flag.Alias];\n",
    )
    .unwrap();
    let request = SnapshotRequest {
        files: vec![
            ("main.ts".into(), FileKind::Module),
            ("dep.ts".into(), FileKind::Module),
        ],
        probes: vec![],
        entry: "main.ts".into(),
        roots: vec!["main.ts".into()],
        edges: vec![Edge {
            from: "main.ts".into(),
            specifier: "./dep.js".encode_utf16().collect(),
            to: "dep.ts".into(),
        }],
        aliases: vec![],
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        tools,
    };
    ProjectSnapshot::capture(root, &request, &"1".repeat(64)).unwrap()
}

#[test]
fn project_driver_matches_frozen_writes_after_the_checkout_disappears() {
    let compiler = compiler();
    let source = "export const enum Flag { Zero = -0, One = 1, Alias = One }\n";
    let snapshot = capture(compiler.tools().clone(), source);
    let expected: serde_json::Value =
        serde_json::from_str(include_str!("../test/project/expected.json")).unwrap();
    let mut requests = vec![];
    for (mode, name) in [
        (EmitMode::Standard, "enum-erased"),
        (EmitMode::Preserve, "enum-preserved"),
    ] {
        let build = compiler.check(&snapshot, mode).unwrap();
        assert!(build.bundle.blockers.is_empty());
        assert!(build.facts.diagnostics.is_empty());
        assert_eq!(build.facts.files.len(), 2);
        assert_eq!(build.facts.edges.len(), 1);
        assert!(!build.facts.symbols.is_empty());
        let writes = expected[name]["outputs"].as_array().unwrap();
        assert_eq!(build.bundle.outputs.len(), writes.len());
        for (actual, expected) in build.bundle.outputs.iter().zip(writes) {
            assert_eq!(actual.path, expected["path"]);
            assert_eq!(actual.digest, expected["sha256"]);
            assert_eq!(actual.bytes, expected["text"].as_str().unwrap().as_bytes());
        }
        requests.push(build.request);
    }
    assert_ne!(requests[0], requests[1]);
    let mut stale = compiler.tools().clone();
    stale.host = "0".repeat(64);
    assert!(
        compiler
            .check(&capture(stale, source), EmitMode::Standard)
            .is_err()
    );
}

#[test]
fn a_dependency_error_keeps_diagnostics_even_when_emit_is_denied() {
    let compiler = compiler();
    let snapshot = capture(
        compiler.tools().clone(),
        "export enum Flag { Zero, Alias }\nexport const n: number = 'bad';\n",
    );
    let build = compiler.check(&snapshot, EmitMode::Deny).unwrap();
    assert!(build.bundle.emit_skipped);
    assert!(build.bundle.outputs.is_empty());
    assert!(!build.bundle.missing.is_empty());
    assert!(build.bundle.blockers.iter().any(|s| s == "diagnostics"));
    let error = &build.facts.diagnostics[0];
    assert_eq!(error["file"], "dep.ts");
    assert_eq!(error["code"], "2322");
    assert_eq!(error["line"], "2");
}
