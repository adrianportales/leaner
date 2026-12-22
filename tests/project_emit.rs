use leaner::project::{
    Edge, EmitMode, FileKind, LoadKind, ProjectCompiler, ProjectSnapshot, SnapshotRequest,
    Toolchain, TranslationTarget,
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
    capture_pair(
        tools,
        "import { Flag } from \"./dep.js\";\nexport const flags = [Flag.Zero, Flag.Alias];\n",
        dependency,
    )
}

fn capture_pair(tools: Toolchain, main: &str, dependency: &str) -> ProjectSnapshot {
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
        // Even preserved const enums here are inlined at the use site.
        // The extra dependency write is outside the runtime closure.
        let heap = build
            .translate_javascript_heap(&snapshot, &Default::default())
            .unwrap();
        assert_eq!(heap.executable.modules.len(), 1);
        assert!(heap.executable.requests.is_empty());
        let plan = build.load_plan(&snapshot).unwrap();
        assert!(plan.is_closed());
        assert_eq!(plan.modules, heap.executable.modules);
        assert!(plan.requests.is_empty());
        assert!(!heap.executable.code.contains("export var Flag"));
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
    let plan = build.load_plan(&snapshot).unwrap();
    assert!(!plan.is_closed());
    assert!(plan.entry.is_none());
    assert!(plan.modules.is_empty());
    assert!(plan.blockers.iter().any(|d| d.code == "JS_PROJECT"));
    assert!(build.bundle.outputs.is_empty());
    assert!(!build.bundle.missing.is_empty());
    assert!(build.bundle.blockers.iter().any(|s| s == "diagnostics"));
    let error = &build.facts.diagnostics[0];
    assert_eq!(error["file"], "dep.ts");
    assert_eq!(error["code"], "2322");
    assert_eq!(error["line"], "2");
}

#[test]
fn linked_project_uses_real_javascript_requests_and_binds_all_evidence() {
    let compiler = compiler();
    let main = "import { twice } from './dep.js'; export const f = (n: bigint) => twice(n) + 1n;";
    let dep = "export function twice(n: bigint): bigint { return n * 2n; }";
    let first = capture_pair(compiler.tools().clone(), main, dep);
    let changed = capture_pair(compiler.tools().clone(), main, &dep.replace("2n", "3n"));
    let mut build = compiler.check(&first, EmitMode::Standard).unwrap();
    let second = compiler.check(&changed, EmitMode::Standard).unwrap();
    let options = leaner::CompileOptions::default();
    let linked = build.translate_javascript(&first, &options).unwrap();
    let edited = second.translate_javascript(&changed, &options).unwrap();
    let executable = &linked.executable;
    let heap = build.translate_javascript_heap(&first, &options).unwrap();
    assert_eq!(heap.snapshot, linked.snapshot);
    assert_eq!(heap.request, linked.request);
    assert_eq!(heap.facts_digest, linked.facts_digest);
    assert_eq!(heap.bundle_digest, linked.bundle_digest);
    assert_ne!(heap.lean_digest, linked.lean_digest);
    assert_eq!(heap.executable.modules, executable.modules);
    assert_eq!(heap.executable.requests, executable.requests);
    assert!(heap.executable.code.contains("Leaner.Source.Heap"));
    let plan = build.load_plan(&first).unwrap();
    assert!(plan.is_closed());
    assert_eq!(plan.entry.as_deref(), Some("dist/main.js"));
    assert_eq!(plan.modules, executable.modules);
    assert_eq!(plan.requests.len(), 1);
    let request = &plan.requests[0];
    assert_eq!(request.kind, LoadKind::Import);
    assert_eq!(request.specifier.as_deref(), Some("./dep.js"));
    assert_eq!(request.resolved.as_deref(), Some("dist/dep.js"));
    assert_eq!(executable.modules.len(), 2);
    assert_eq!(executable.modules[0].path, "dist/main.js");
    assert_eq!(executable.requests[0].resolved, "dist/dep.js");
    assert_eq!(executable.modules[0], edited.executable.modules[0]);
    assert!(executable.code.contains("(.bigint 2)"));
    assert!(edited.executable.code.contains("(.bigint 3)"));
    assert_ne!(linked.lean_digest, edited.lean_digest);
    let declaration = |b: &leaner::project::ProjectBuild| {
        b.bundle
            .outputs
            .iter()
            .find(|w| w.path == "dist/dep.d.ts")
            .unwrap()
            .digest
            .clone()
    };
    assert_eq!(declaration(&build), declaration(&second));
    assert_eq!(
        build.translate_javascript(&changed, &options).unwrap_err()[0].code,
        "JS_PROJECT"
    );
    assert_eq!(
        build.translate_javascript(&first, &options).unwrap(),
        linked
    );
    build
        .bundle
        .outputs
        .iter_mut()
        .find(|w| w.path == "dist/dep.js")
        .unwrap()
        .bytes
        .push(b' ');
    assert!(build.load_plan(&first).is_err());
    assert_eq!(
        build
            .translate_javascript_heap(&first, &options)
            .unwrap_err()[0]
            .code,
        "JS_PROJECT"
    );
    assert_eq!(
        build.translate_javascript(&first, &options).unwrap_err()[0].code,
        "JS_PROJECT"
    );
}

#[test]
fn project_type_only_edges_do_not_become_runtime_imports() {
    let compiler = compiler();
    let snapshot = capture_pair(
        compiler.tools().clone(),
        "import type { Token } from './dep.js'; export function f(n: Token) { return !n; }",
        "export type Token = boolean; export function unused() { return new Date(); }",
    );
    let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
    assert_eq!(build.facts.edges.len(), 1);
    let linked = build
        .translate_javascript(&snapshot, &Default::default())
        .unwrap();
    assert!(linked.executable.requests.is_empty());
    assert_eq!(linked.executable.modules.len(), 1);
    assert!(!linked.executable.code.contains("unused"));
    let heap = build
        .translate_javascript_heap(&snapshot, &Default::default())
        .unwrap();
    assert!(heap.executable.requests.is_empty());
    assert!(!heap.executable.code.contains("unused"));
    let unchecked = compiler.check(&snapshot, EmitMode::Unchecked).unwrap();
    assert!(
        unchecked
            .translation_artifact(&snapshot, &Default::default(), TranslationTarget::Heap)
            .is_err()
    );
    let error = unchecked
        .translate_javascript(&snapshot, &Default::default())
        .unwrap_err();
    assert_eq!(error[0].code, "JS_PROJECT");
    assert!(error[0].message.contains("unchecked"));
}

#[test]
fn a_resolved_declaration_cannot_supply_a_missing_runtime_module() {
    let compiler = compiler();
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("main.ts"),
        "import { get } from './dep.js'; export const read = () => get();",
    )
    .unwrap();
    fs::write(
        dir.path().join("dep.d.ts"),
        "export declare function get(): bigint;",
    )
    .unwrap();
    let plan = SnapshotRequest {
        files: vec![
            ("main.ts".into(), FileKind::Module),
            ("dep.d.ts".into(), FileKind::Declaration),
        ],
        probes: vec![
            ("dep.ts".into(), FileKind::Module),
            ("dep.tsx".into(), FileKind::Module),
        ],
        entry: "main.ts".into(),
        roots: vec!["main.ts".into()],
        edges: vec![],
        aliases: vec![],
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        tools: compiler.tools().clone(),
    };
    let snapshot = ProjectSnapshot::capture(dir.path(), &plan, &"1".repeat(64)).unwrap();
    let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
    assert!(build.bundle.blockers.is_empty());
    assert_eq!(build.facts.edges[0].to.as_deref(), Some("dep.d.ts"));
    let inventory = build.load_plan(&snapshot).unwrap();
    assert!(!inventory.is_closed());
    assert_eq!(inventory.requests.len(), 1);
    assert_eq!(inventory.requests[0].resolved, None);
    assert_eq!(inventory.blockers[0].code, "JS_LINK");
    assert!(inventory.blockers[0].message.contains("./dep.js"));
    assert!(
        build
            .translation_artifact(
                &snapshot,
                &Default::default(),
                TranslationTarget::JavaScript
            )
            .is_err()
    );
    let error = build
        .translate_javascript(&snapshot, &Default::default())
        .unwrap_err();
    assert_eq!(error[0].code, "JS_LINK");
    assert_eq!(error[0].file_name, "dist/main.js");
    assert!(error[0].message.contains("./dep.js"));
}

#[test]
fn publication_binds_the_rebuilt_translation_and_never_replaces_a_generation() {
    let compiler = compiler();
    let prepare = |value| {
        let snapshot = capture_pair(
            compiler.tools().clone(),
            "import { n } from './dep.js'; export function read() { return n(); }",
            &format!("export function n(): bigint {{ return {value}n; }}"),
        );
        let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
        build
            .translation_artifact(&snapshot, &Default::default(), TranslationTarget::Heap)
            .unwrap()
    };
    let old = prepare(1);
    let new = prepare(2);
    assert_ne!(old.digest(), new.digest());
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    old.stage(root).unwrap().publish().unwrap();
    prepare(1).verify(root).unwrap();
    let path = root.join(format!("{}.json", old.digest()));
    let bytes = fs::read(&path).unwrap();
    use sha2::{Digest, Sha256};
    assert_eq!(format!("{:x}", Sha256::digest(&bytes)), old.digest());
    let data: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(data["target"], "heap");
    assert_eq!(
        data["translation"]["executable"]["requests"][0]["resolved"],
        "dist/dep.js"
    );
    drop(new.stage(root).unwrap());
    assert_eq!(fs::read_dir(root).unwrap().count(), 1);
    assert_eq!(
        new.verify(root).unwrap_err().kind(),
        std::io::ErrorKind::NotFound
    );
    let first = new.stage(root).unwrap();
    let second = new.stage(root).unwrap();
    let start = std::sync::Barrier::new(2);
    std::thread::scope(|scope| {
        let writer = scope.spawn(|| {
            start.wait();
            first.publish()
        });
        start.wait();
        let other = second.publish();
        let results = [writer.join().unwrap(), other];
        assert_eq!(results.iter().filter(|r| r.is_ok()).count(), 1);
        assert_eq!(
            results.into_iter().find_map(Result::err).unwrap().kind(),
            std::io::ErrorKind::AlreadyExists
        );
    });
    new.verify(root).unwrap();
    old.verify(root).unwrap();
    assert_eq!(fs::read(&path).unwrap(), bytes);
}

#[test]
fn publication_rejects_changed_staging_files_corruption_and_aliases() {
    let compiler = compiler();
    let snapshot = capture_pair(
        compiler.tools().clone(),
        "import { n } from './dep.js'; export function read() { return n(); }",
        "export function n(): bigint { return 1n; }",
    );
    let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
    let artifact = build
        .translation_artifact(
            &snapshot,
            &Default::default(),
            TranslationTarget::JavaScript,
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let staged = artifact.stage(root).unwrap();
    let temporary = fs::read_dir(root).unwrap().next().unwrap().unwrap().path();
    fs::write(temporary, b"unexpected").unwrap();
    assert!(staged.publish().is_err());
    assert_eq!(fs::read_dir(root).unwrap().count(), 0);

    artifact.stage(root).unwrap().publish().unwrap();
    let path = root.join(format!("{}.json", artifact.digest()));
    let alias = root.join("alias");
    fs::hard_link(&path, &alias).unwrap();
    assert!(artifact.verify(root).is_err());
    fs::remove_file(&alias).unwrap();
    fs::write(&path, b"corrupt").unwrap();
    assert!(artifact.verify(root).is_err());
    assert!(artifact.stage(root).unwrap().publish().is_err());
    assert_eq!(fs::read(&path).unwrap(), b"corrupt");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        fs::rename(&path, &alias).unwrap();
        symlink(&alias, &path).unwrap();
        assert!(artifact.verify(root).is_err());
        assert!(artifact.stage(root).unwrap().publish().is_err());
        assert_eq!(fs::read(&alias).unwrap(), b"corrupt");
        let linked = root.join("linked");
        symlink(root, &linked).unwrap();
        assert!(artifact.stage(&linked.join(".")).is_err());
        assert!(artifact.verify(&linked).is_err());
    }
}

#[test]
fn load_inventory_keeps_reexports_and_collects_transitive_blockers_without_lowering() {
    let compiler = compiler();
    let dir = tempfile::tempdir().unwrap();
    let files = [
        (
            "main.ts",
            "export * from './barrel.js'; import './barrel.js';",
        ),
        (
            "barrel.ts",
            "export { a } from './a.js'; export { b } from './b.js';",
        ),
        ("a.d.ts", "export declare const a: string;"),
        ("b.d.ts", "export declare const b: number;"),
    ];
    for (name, source) in files {
        fs::write(dir.path().join(name), source).unwrap();
    }
    let edge = Edge {
        from: "main.ts".into(),
        specifier: "./barrel.js".encode_utf16().collect(),
        to: "barrel.ts".into(),
    };
    let plan = SnapshotRequest {
        files: files
            .iter()
            .map(|(name, _)| {
                (
                    (*name).to_owned(),
                    if name.ends_with(".d.ts") {
                        FileKind::Declaration
                    } else {
                        FileKind::Module
                    },
                )
            })
            .collect(),
        probes: ["a.ts", "a.tsx", "b.ts", "b.tsx"]
            .map(|p| (p.into(), FileKind::Module))
            .to_vec(),
        entry: "main.ts".into(),
        roots: vec!["main.ts".into()],
        edges: vec![edge.clone(), edge],
        aliases: vec![],
        configs: vec![],
        environment: vec![],
        runtime: vec![],
        tools: compiler.tools().clone(),
    };
    let snapshot = ProjectSnapshot::capture(dir.path(), &plan, &"1".repeat(64)).unwrap();
    let build = compiler.check(&snapshot, EmitMode::Standard).unwrap();
    assert!(build.bundle.blockers.is_empty());
    let inventory = build.load_plan(&snapshot).unwrap();
    assert!(!inventory.is_closed());
    assert_eq!(inventory.modules.len(), 2);
    assert_eq!(
        inventory
            .requests
            .iter()
            .map(|r| (r.kind, r.specifier.as_deref(), r.resolved.as_deref()))
            .collect::<Vec<_>>(),
        [
            (
                LoadKind::Reexport,
                Some("./barrel.js"),
                Some("dist/barrel.js")
            ),
            (
                LoadKind::Import,
                Some("./barrel.js"),
                Some("dist/barrel.js")
            ),
            (LoadKind::Reexport, Some("./a.js"), None),
            (LoadKind::Reexport, Some("./b.js"), None),
        ]
    );
    assert_eq!(inventory.blockers.len(), 2);
    for (d, missing) in inventory.blockers.iter().zip(["./a.js", "./b.js"]) {
        assert_eq!(d.code, "JS_LINK");
        assert_eq!(d.file_name, "dist/barrel.js");
        assert!(d.message.contains("dist/main.js -> dist/barrel.js"));
        assert!(d.message.contains(missing));
    }
}
