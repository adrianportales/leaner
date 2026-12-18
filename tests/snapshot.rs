use leaner::project::{
    Alias, Binding, Edge, FileKind, Library, ProjectSnapshot, RuntimePath, SnapshotError,
    SnapshotRequest, Toolchain, ViewError,
};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn request() -> SnapshotRequest {
    SnapshotRequest {
        files: vec![
            ("src/main.ts".into(), FileKind::Module),
            ("package-lock.json".into(), FileKind::Lock),
        ],
        aliases: vec![
            Alias {
                path: "other.ts".into(),
                target: "src/main.ts".into(),
            },
            Alias {
                path: "alias.ts".into(),
                target: "other.ts".into(),
            },
        ],
        probes: vec![
            ("src/missing.ts".into(), FileKind::Module),
            ("src/main.ts".into(), FileKind::Module),
        ],
        entry: "src/main.ts".into(),
        roots: vec!["src/main.ts".into()],
        tools: Toolchain {
            adapter: "a".repeat(64),
            compiler: "b".repeat(64),
            host: "c".repeat(64),
            libraries: vec![Library {
                digest: "d".repeat(64),
                path: "lib.es5.d.ts".into(),
            }],
        },
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        edges: vec![],
    }
}

fn capture(dir: &Path, request: &SnapshotRequest) -> ProjectSnapshot {
    ProjectSnapshot::capture(dir, request, &"1".repeat(64)).unwrap()
}

const SOURCE: &str = "export const mark = \"🚀\";\n";
fn prepare(root: &Path) {
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/main.ts"), SOURCE).unwrap();
    fs::write(root.join("package-lock.json"), "{}\n").unwrap();
}

#[test]
fn all_shared_vectors_have_the_reviewed_disposition_and_round_trip() {
    let mut counts = [0, 0];
    for item in fs::read_dir("tests/w05").unwrap() {
        let path = item.unwrap().path();
        if path.extension().is_none_or(|ext| ext != "wire") {
            continue;
        }
        let wire = fs::read(&path).unwrap();
        let result = ProjectSnapshot::decode(&wire);
        if path
            .file_name()
            .unwrap()
            .to_str()
            .unwrap()
            .starts_with("ok-")
        {
            let snapshot = result.unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            assert_eq!(snapshot.encode(), wire, "{}", path.display());
            counts[0] += 1;
        } else {
            assert!(result.is_err(), "{}", path.display());
            counts[1] += 1;
        }
    }
    assert_eq!(counts, [4, 27]);
}

#[test]
fn relocation_is_invisible_but_raw_bytes_and_runtime_paths_matter() {
    let outer = tempdir().unwrap();
    let mut plan = request();
    for name in ["one", "réplique"] {
        let root = outer.path().join(name);
        prepare(&root);
        assert_eq!(
            capture(&root, &plan).encode(),
            include_bytes!("w05/ok-lf.wire")
        );
        fs::write(root.join("src/main.ts"), format!("\u{feff}{SOURCE}")).unwrap();
        assert_eq!(
            capture(&root, &plan).encode(),
            include_bytes!("w05/ok-bom.wire")
        );
        fs::write(root.join("src/main.ts"), SOURCE.replace('\n', "\r\n")).unwrap();
        assert_eq!(
            capture(&root, &plan).encode(),
            include_bytes!("w05/ok-crlf.wire")
        );
    }
    let root = outer.path().join("one");
    let before = capture(&root, &plan);
    plan.runtime.push(RuntimePath {
        path: "alias.ts".into(),
        value: vec![0xd800, 0],
    });
    let after = capture(&root, &plan);
    assert_ne!(before.request_digest(), after.request_digest());
    let decoded = ProjectSnapshot::decode(&after.encode()).unwrap();
    assert_eq!(decoded.payload().runtime[0].value, [0xd800, 0]);
    assert_eq!(before.payload().files, decoded.payload().files);
}

#[test]
fn capture_matches_the_graph_vector_and_binds_configuration_and_resolution() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    prepare(root);
    fs::write(root.join("tsconfig.json"), "{}").unwrap();
    let mut plan = request();
    plan.files.push(("tsconfig.json".into(), FileKind::Config));
    plan.configs.push("tsconfig.json".into());
    plan.edges.push(Edge {
        from: plan.entry.clone(),
        specifier: "./main.js".encode_utf16().collect(),
        to: plan.entry.clone(),
    });
    plan.environment.push(Binding {
        name: "EMPTY".into(),
        value: vec![],
    });
    plan.runtime.push(RuntimePath {
        path: "alias.ts".into(),
        value: vec![0xd800, 0, 0xd83d, 0xde80],
    });
    let graph = capture(root, &plan);
    assert_eq!(graph.encode(), include_bytes!("w05/ok-graph.wire"));
    let changed = |p| assert_ne!(graph.request_digest(), capture(root, p).request_digest());
    let mut variant = plan.clone();
    variant.edges.clear();
    changed(&variant);
    let mut variant = plan.clone();
    variant.environment.clear();
    changed(&variant);
    fs::write(root.join("package-lock.json"), "{}").unwrap();
    changed(&plan);
    fs::write(root.join("package-lock.json"), "{}\n").unwrap();
    fs::write(root.join("tsconfig.json"), "{}\n").unwrap();
    changed(&plan);
    plan.probes[1].1 = FileKind::Config;
    assert!(ProjectSnapshot::capture(root, &plan, &"1".repeat(64)).is_err());
}

#[test]
fn oversized_plans_are_rejected_before_opening_the_root() {
    let dir = tempdir().unwrap();
    let root = dir.path().join("never-created");
    let check = |plan| {
        assert_eq!(
            ProjectSnapshot::capture(&root, plan, &"1".repeat(64)).unwrap_err(),
            SnapshotError::Limit
        );
    };
    let mut plan = request();
    plan.aliases.resize(257, plan.aliases[0].clone());
    check(&plan);
    let mut plan = request();
    plan.runtime.push(RuntimePath {
        path: plan.entry.clone(),
        value: vec![0; 4097],
    });
    check(&plan);
    let mut plan = request();
    plan.tools
        .libraries
        .resize(254, plan.tools.libraries[0].clone());
    check(&plan);
}

#[test]
fn declared_misses_are_frozen_and_denied_reads_are_not_misses() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    prepare(root);
    let mut plan = request();
    let old = capture(root, &plan);
    fs::write(root.join("src/missing.ts"), "").unwrap();
    fs::write(root.join("src/private.ts"), "secret").unwrap();
    let new = capture(root, &plan);
    assert_eq!(old.read("src/missing.ts"), Ok(None));
    assert_eq!(new.read("src/missing.ts"), Ok(Some(b"".as_slice())));
    assert_ne!(old.request_digest(), new.request_digest());
    for path in ["alias.ts", "other.ts", "src/main.ts"] {
        assert_eq!(old.read(path), Ok(Some(SOURCE.as_bytes())));
    }
    assert_eq!(new.read("src/private.ts"), Err(ViewError::Policy));
    assert_eq!(new.read("../secret"), Err(ViewError::Policy));
    fs::remove_file(root.join("src/missing.ts")).unwrap();
    assert_eq!(old.encode(), capture(root, &plan).encode());
    plan.probes.pop();
    assert_ne!(old.request_digest(), capture(root, &plan).request_digest());
}

#[test]
fn build_and_resolution_identities_and_size_limits_are_enforced() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    prepare(root);
    let mut plan = request();
    let old = capture(root, &plan);
    assert!(ProjectSnapshot::capture(root, &plan, "bad").is_err());
    let other = ProjectSnapshot::capture(root, &plan, &"2".repeat(64)).unwrap();
    assert_ne!(old.request_digest(), other.request_digest());
    plan.tools.libraries[0].digest = "e".repeat(64);
    assert_ne!(old.request_digest(), capture(root, &plan).request_digest());
    plan.aliases[0].target = "alias.ts".into();
    assert!(ProjectSnapshot::capture(root, &plan, &"1".repeat(64)).is_err());
    assert!(ProjectSnapshot::decode(&vec![b'['; 1_048_577]).is_err());
    assert!(ProjectSnapshot::decode(&[b'['; 9]).is_err());
}
