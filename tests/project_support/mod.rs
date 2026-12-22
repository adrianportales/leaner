use leaner::project::{
    Edge, FileKind, ProjectCompiler, ProjectSnapshot, SnapshotRequest, Toolchain,
};
use std::{fs, path::Path, process::Command};

pub fn compiler() -> ProjectCompiler {
    let node = Command::new("node")
        .args(["-p", "process.execPath"])
        .output()
        .unwrap();
    assert!(node.status.success());
    let node = String::from_utf8(node.stdout).unwrap();
    let package = Path::new(env!("CARGO_MANIFEST_DIR")).join("node_modules/typescript");
    ProjectCompiler::new(Path::new(node.trim()), &package).unwrap()
}

pub fn capture_pair(tools: Toolchain, main: &str, dependency: &str) -> ProjectSnapshot {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("dep.ts"), dependency).unwrap();
    fs::write(root.join("main.ts"), main).unwrap();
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
