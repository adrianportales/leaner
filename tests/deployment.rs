mod project_support;

use leaner::project::{EmitMode, OutputKind, TranslationTarget};
use project_support::{capture_pair, compiler};
use std::{fs, io::ErrorKind};

#[test]
fn deployment_verifies_actual_reachable_files_without_a_live_source_tree() {
    let driver = compiler();
    let snapshot = capture_pair(
        driver.tools().clone(),
        "import { f } from './dep.js'; export function g(x: boolean) { return f(x); }",
        "export function f(x: boolean) { return !x; }",
    );
    let build = driver.check(&snapshot, EmitMode::Standard).unwrap();
    let options = leaner::CompileOptions::default();
    let target = TranslationTarget::JavaScript;
    let manifest = driver
        .manifest_artifact(
            &snapshot,
            EmitMode::Standard,
            &options,
            target,
            &"a".repeat(64),
        )
        .unwrap();
    let compact = build
        .translation_artifact(&snapshot, &options, target)
        .unwrap();

    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("dist")).unwrap();
    for write in &build.bundle.outputs {
        if write.kind == OutputKind::Javascript {
            fs::write(root.join(&write.path), &write.bytes).unwrap();
        }
    }
    // Neither unrelated scripts nor metadata supply an executable module.
    fs::write(root.join("dist/unreachable.js"), b"bad(").unwrap();
    fs::write(root.join("dist/dep.d.ts"), b"unrelated").unwrap();
    fs::write(root.join("dist/main.js.map"), [0xff]).unwrap();
    let dep = root.join("dist/dep.js");
    let original = fs::read(&dep).unwrap();
    for artifact in [&manifest, &compact] {
        artifact.verify_deployment(root).unwrap();
        fs::write(&dep, b"export function f(x) { return x; }").unwrap();
        let changed = artifact.verify_deployment(root).unwrap_err();
        assert_eq!(changed.kind(), ErrorKind::InvalidData);
        assert!(changed.to_string().contains("dist/dep.js"));
        fs::remove_file(&dep).unwrap();
        let missing = artifact.verify_deployment(root).unwrap_err();
        assert_eq!(missing.kind(), ErrorKind::NotFound);
        assert!(missing.to_string().contains("dist/dep.js"));
        fs::write(&dep, &original).unwrap();
        artifact.verify_deployment(root).unwrap();
    }

    let alias = root.join("alias");
    fs::hard_link(&dep, &alias).unwrap();
    assert!(manifest.verify_deployment(root).is_err());
    fs::remove_file(&alias).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let wrong_case = root.join("dist/DEP.js");
        fs::rename(&dep, &wrong_case).unwrap();
        assert!(manifest.verify_deployment(root).is_err());
        fs::rename(&wrong_case, &dep).unwrap();
        fs::rename(&dep, &alias).unwrap();
        symlink(&alias, &dep).unwrap();
        assert!(manifest.verify_deployment(root).is_err());
        fs::remove_file(&dep).unwrap();
        fs::rename(&alias, &dep).unwrap();
        let out = root.join("copies");
        fs::rename(root.join("dist"), &out).unwrap();
        symlink(&out, root.join("dist")).unwrap();
        assert!(manifest.verify_deployment(root).is_err());
    }
}

#[test]
fn type_only_edges_require_no_deployed_script() {
    let driver = compiler();
    let snapshot = capture_pair(
        driver.tools().clone(),
        "import type { Flag } from './dep.js'; export function g(x: Flag) { return !x; }",
        "export type Flag = boolean;",
    );
    let build = driver.check(&snapshot, EmitMode::Standard).unwrap();
    let artifact = driver
        .manifest_artifact(
            &snapshot,
            EmitMode::Standard,
            &Default::default(),
            TranslationTarget::Heap,
            &"b".repeat(64),
        )
        .unwrap();
    let dir = tempfile::tempdir().unwrap();
    fs::create_dir(dir.path().join("dist")).unwrap();
    let entry = build
        .bundle
        .outputs
        .iter()
        .find(|w| w.path == "dist/main.js")
        .unwrap();
    fs::write(dir.path().join(&entry.path), &entry.bytes).unwrap();
    artifact.verify_deployment(dir.path()).unwrap();
}
