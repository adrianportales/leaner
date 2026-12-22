use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::{TempDir, tempdir};

fn project() -> TempDir {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::create_dir(root.join("src")).unwrap();
    fs::create_dir(root.join("out")).unwrap();
    fs::write(
        root.join("src/main.ts"),
        "import { f } from './dep.js'; export function g(x: boolean) { return f(x); }",
    )
    .unwrap();
    fs::write(
        root.join("src/dep.ts"),
        "export function f(x: boolean) { return !x; }",
    )
    .unwrap();
    fs::write(
        root.join("src/project.json"),
        json!({
            "schema":"LeanerProject/1.0", "roots":["main.ts"], "entry":"main.ts",
            "files":[{"path":"main.ts","kind":"module"},{"path":"dep.ts","kind":"module"}],
            "probes":[{"path":"package.json","kind":"package"}],
            "edges":[{"from":"main.ts","specifier":"./dep.js","to":"dep.ts"}],
        })
        .to_string(),
    )
    .unwrap();
    dir
}

fn command(dir: &Path, op: &str, extra: &[&str]) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_leaner"));
    cmd.current_dir(dir)
        .args(["src/project.json", "--json", "--project", op])
        .args(extra);
    cmd
}

fn result(out: Output, code: i32) -> Value {
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert_eq!(out.status.code(), Some(code), "{stderr}");
    if out.stdout.is_empty() {
        serde_json::from_str(&stderr).unwrap()
    } else {
        assert!(stderr.is_empty(), "{stderr}");
        serde_json::from_slice(&out.stdout).unwrap()
    }
}

fn run(dir: &Path, op: &str, extra: &[&str], code: i32) -> Value {
    result(command(dir, op, extra).output().unwrap(), code)
}

#[test]
fn cli_rebuilds_before_checking_a_specific_immutable_generation() {
    let dir = project();
    let root = dir.path();
    let receipt = run(root, "translate", &["-o", "out"], 0);
    assert_eq!(receipt["schema"], "ProjectReceipt/1.0");
    let digest = receipt["digest"].as_str().unwrap();
    let path = root.join(format!("out/{digest}.json"));
    let bytes = fs::read(&path).unwrap();
    assert_eq!(digest, format!("{:x}", Sha256::digest(&bytes)));
    let manifest: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(manifest["family"], "ArtifactManifest");
    assert_eq!(
        manifest["producer"],
        format!(
            "{:x}",
            Sha256::digest(fs::read(env!("CARGO_BIN_EXE_leaner")).unwrap())
        )
    );
    let check = ["-o", "out", "--expect", digest];
    assert_eq!(run(root, "freshness", &check, 0)["digest"], digest);
    assert_eq!(run(root, "translate", &[], 0), manifest);

    // Same TypeScript signature and declaration, different implementation.
    let previous = fs::read(root.join("src/dep.ts")).unwrap();
    fs::write(
        root.join("src/dep.ts"),
        "export function f(x: boolean) { return x; }",
    )
    .unwrap();
    assert_eq!(run(root, "freshness", &check, 1)[0]["code"], "CLI_STALE");
    assert_eq!(fs::read(&path).unwrap(), bytes);
    fs::write(root.join("src/dep.ts"), previous).unwrap();
    fs::write(root.join("src/package.json"), "{}").unwrap();
    assert_eq!(run(root, "freshness", &check, 1)[0]["code"], "CLI_STALE");
    fs::remove_file(root.join("src/package.json")).unwrap();
    assert_eq!(run(root, "translate", &["-o", "out"], 0), receipt);

    fs::write(&path, b"forged").unwrap();
    assert_eq!(run(root, "freshness", &check, 1)[0]["code"], "CLI_STALE");
    assert_eq!(
        run(root, "translate", &["-o", "out"], 1)[0]["code"],
        "CLI_STALE"
    );
    assert_eq!(fs::read(&path).unwrap(), b"forged");
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 1);
}

#[test]
fn inventory_explains_missing_runtime_writes_and_rejected_emits() {
    let dir = project();
    let root = dir.path();
    let plan = root.join("src/project.json");
    fs::write(
        root.join("src/dep.d.ts"),
        "export declare function f(x: boolean): boolean;",
    )
    .unwrap();
    fs::remove_file(root.join("src/dep.ts")).unwrap();
    let mut spec: Value = serde_json::from_slice(&fs::read(&plan).unwrap()).unwrap();
    spec["files"][1] = json!({"path":"dep.d.ts","kind":"declaration"});
    // W05 caller-supplied module edges cannot target a declaration.
    // The W06 compiler independently resolves the declaration from the view.
    spec["edges"] = json!([]);
    spec["probes"] = json!([{"path":"dep.ts","kind":"module"},{"path":"dep.tsx","kind":"module"}]);
    fs::write(&plan, spec.to_string()).unwrap();
    let inventory = run(root, "inventory", &[], 1);
    assert_eq!(inventory["schema"], "ProjectInventory/1.0");
    assert_eq!(inventory["status"], "blocked");
    assert_eq!(inventory["compiler"]["blockers"], json!([]));
    assert_eq!(inventory["compiler"]["edges"][0]["to"], "dep.d.ts");
    assert_eq!(
        inventory["loadPlan"]["requests"][0]["specifier"],
        "./dep.js"
    );
    assert!(
        inventory["loadPlan"]["blockers"][0]["message"]
            .as_str()
            .unwrap()
            .contains("main.js")
    );
    run(root, "translate", &["-o", "out"], 1);

    spec["mode"] = json!("deny");
    fs::write(&plan, spec.to_string()).unwrap();
    fs::write(root.join("src/main.ts"), "export const bad: boolean = 42;").unwrap();
    let denied = run(root, "inventory", &[], 1);
    assert_eq!(denied["compiler"]["emitSkipped"], true);
    assert_eq!(denied["compiler"]["writes"], json!([]));
    assert!(
        !denied["compiler"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty()
    );
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 0);
}

#[test]
fn project_usage_is_disjoint_from_the_compatibility_adapter() {
    let dir = project();
    let root = dir.path();
    for (op, extra) in [
        ("translate", vec!["--check"]),
        ("translate", vec!["--module", "a.js=a"]),
        ("translate", vec!["--verify"]),
        ("translate", vec!["--script"]),
        ("translate", vec!["--javascript"]),
        ("translate", vec!["--numbers", "int"]),
        ("inventory", vec!["-o", "out"]),
        ("inventory", vec!["--heap"]),
        ("freshness", vec!["-o", "out"]),
        ("elaborate", vec!["-o", "out"]),
        ("certify", vec!["--expect", &"a".repeat(64)]),
        ("certify", vec!["-o", "out", "--expect", "ABC"]),
        (
            "certify",
            vec!["-o", "out", "--expect", &"a".repeat(64), "--heap"],
        ),
        ("freshness", vec!["--expect", &"a".repeat(64)]),
        ("freshness", vec!["--expect", "ABC", "-o", "out"]),
        ("translate", vec!["--expect", "ABC"]),
    ] {
        assert_eq!(run(root, op, &extra, 2)[0]["code"], "CLI_USAGE");
    }
    let plan = root.join("src/project.json");
    let spec = fs::read_to_string(&plan).unwrap();
    for malformed in [
        spec.replace("1.0", "2.0"),
        spec.replacen('{', r#"{"node":"./run","#, 1),
        spec.replacen('{', r#"{"entry":"evil.ts","#, 1),
        spec.replace("dep.ts", "../outside.ts"),
        spec.replacen('{', r#"{"mode":null,"#, 1),
        spec.replace(
            r#"{"kind":"module","path":"main.ts"}"#,
            r#"["main.ts","module"]"#,
        ),
        spec.replace(r#""kind":"package""#, r#""kind":{"package":null}"#),
    ] {
        fs::write(&plan, malformed).unwrap();
        run(root, "translate", &["-o", "out"], 2);
    }
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 0);
}

#[cfg(unix)]
fn install_launcher(root: &Path, script: &str) {
    use std::os::unix::fs::{PermissionsExt, symlink};
    let node = Command::new("node")
        .args(["-p", "process.execPath"])
        .output()
        .unwrap();
    assert!(node.status.success());
    symlink(
        String::from_utf8(node.stdout).unwrap().trim(),
        root.join("host"),
    )
    .unwrap();
    // Trigger changes at a known point in a worker, without relying on timing.
    let launcher = root.join("node");
    fs::write(
        &launcher,
        format!("#!/bin/sh\n{script}\nexec \"${{0%/*}}/host\" \"$@\"\n"),
    )
    .unwrap();
    fs::set_permissions(&launcher, fs::Permissions::from_mode(0o700)).unwrap();
}

#[cfg(unix)]
#[test]
fn live_probe_drift_cancels_publication_and_cleans_up_staging() {
    let dir = project();
    let root = dir.path();
    install_launcher(
        root,
        r#"if [ "$3" = check ]; then printf '%s' '{}' > "${0%/*}/src/package.json"; fi"#,
    );
    let mut cmd = command(root, "translate", &["-o", "out"]);
    let diag = result(cmd.env("PATH", root).output().unwrap(), 1);
    assert_eq!(diag[0]["code"], "CLI_STALE");
    assert_eq!(
        fs::read_to_string(root.join("src/package.json")).unwrap(),
        "{}"
    );
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 0);
}

#[cfg(unix)]
#[test]
fn parser_drift_after_private_copy_withholds_the_report_and_publication() {
    let dir = project();
    let root = dir.path();
    install_launcher(
        root,
        r#"if [ "$2" = --input-type=commonjs ] && [ -f "${0%/*}/change" ]; then
    printf '%s' 'changed after capture' > "${0%/*}/parser/dist/acorn.js"
fi"#,
    );
    let original = std::env::var_os("LEANER_ACORN")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("node_modules/acorn"));
    let parser = root.join("parser");
    fs::create_dir_all(parser.join("dist")).unwrap();
    let path = parser.join("dist/acorn.js");
    let pinned = fs::read(original.join("dist/acorn.js")).unwrap();
    fs::write(&path, &pinned).unwrap();
    let invoke = |op, args: &[&str]| {
        command(root, op, args)
            .env("PATH", root)
            .env("LEANER_ACORN", &parser)
            .output()
            .unwrap()
    };

    // Before capture, a bad installation is a tool failure.
    fs::write(&path, [&pinned[..], b" "].concat()).unwrap();
    assert_eq!(result(invoke("inventory", &[]), 2)[0]["code"], "CLI_ACORN");
    fs::write(&path, &pinned).unwrap();
    let receipt = result(invoke("translate", &["-o", "out"]), 0);
    let digest = receipt["digest"].as_str().unwrap();
    let publication = root.join(format!("out/{digest}.json"));
    let bytes = fs::read(&publication).unwrap();
    let check = ["-o", "out", "--expect", digest];
    fs::create_dir(root.join("other")).unwrap();
    fs::write(root.join("change"), []).unwrap();
    for (op, args) in [
        ("translate", &["-o", "other"][..]),
        ("inventory", &[]),
        ("freshness", &check),
    ] {
        let output = invoke(op, args);
        assert_eq!(fs::read(&path).unwrap(), b"changed after capture");
        assert!(output.stdout.is_empty(), "{op}");
        assert_eq!(result(output, 1)[0]["code"], "CLI_STALE");
        assert_eq!(fs::read_dir(root.join("other")).unwrap().count(), 0);
        assert_eq!(fs::read(&publication).unwrap(), bytes);
        fs::write(&path, &pinned).unwrap();
    }
    fs::remove_file(root.join("change")).unwrap();
    assert_eq!(result(invoke("freshness", &check), 0)["status"], "fresh");
}

#[test]
fn simultaneous_publishers_share_only_an_identical_complete_generation() {
    use std::process::Stdio;
    let dir = project();
    let root = dir.path();
    let args = ["--heap", "--namespace", "ClosedGraph", "-o", "out"];
    let start = || {
        command(root, "translate", &args)
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap()
    };
    let first = start();
    let second = start();
    let receipt = result(first.wait_with_output().unwrap(), 0);
    assert_eq!(result(second.wait_with_output().unwrap(), 0), receipt);
    let digest = receipt["digest"].as_str().unwrap();
    let path = root.join(format!("out/{digest}.json"));
    let bytes = fs::read(&path).unwrap();
    assert_eq!(digest, format!("{:x}", Sha256::digest(&bytes)));
    let artifact: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(artifact["payload"]["request"]["target"], "heap");
    assert_eq!(artifact["payload"]["request"]["namespace"], "ClosedGraph");
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 1);
    fs::hard_link(&path, root.join("alias")).unwrap();
    assert_eq!(run(root, "translate", &args, 2)[0]["code"], "CLI_IO");
    assert_eq!(fs::read(&path).unwrap(), bytes);
}

#[test]
fn freshness_can_require_an_exact_deployed_closure() {
    let dir = project();
    let root = dir.path();
    let receipt = run(root, "translate", &["-o", "out"], 0);
    let digest = receipt["digest"].as_str().unwrap();
    let check = ["-o", "out", "--expect", digest, "--deployed", "served"];
    fs::create_dir_all(root.join("served/dist")).unwrap();
    // The stock TypeScript compiler emits these files for this fixture.
    fs::write(root.join("served/dist/main.js"),"import { f } from './dep.js';\nexport function g(x) { return f(x); }\n//# sourceMappingURL=main.js.map").unwrap();
    let dep = root.join("served/dist/dep.js");
    let missing = run(root, "freshness", &check, 1);
    assert_eq!(missing[0]["code"], "CLI_STALE");
    assert!(missing[0]["message"].as_str().unwrap().contains("dep.js"));
    fs::write(
        &dep,
        "export function f(x) { return !x; }\n//# sourceMappingURL=dep.js.map",
    )
    .unwrap();
    let matched = run(root, "freshness", &check, 0);
    assert_eq!(matched["deployment"], "matched");
    assert_eq!(matched["digest"], digest);
    fs::write(
        &dep,
        "export function f(x) { return x; }\n//# sourceMappingURL=dep.js.map",
    )
    .unwrap();
    assert_eq!(run(root, "freshness", &check, 1)[0]["code"], "CLI_STALE");
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 1);
    assert_eq!(
        run(root, "translate", &["--deployed", "served"], 2)[0]["code"],
        "CLI_USAGE"
    );
}

#[test]
fn proof_requests_require_the_exact_publication_and_never_write_on_failure() {
    let dir = project();
    let root = dir.path();
    let receipt = run(root, "translate", &["-o", "out"], 0);
    let digest = receipt["digest"].as_str().unwrap();
    let args = ["-o", "out", "--expect", digest];
    let path = root.join(format!("out/{digest}.json"));
    let original = fs::read(&path).unwrap();
    let check = |op: &str, code: i32| {
        result(
            command(root, op, &args)
                .env("LEAN", root.join("missing-lean"))
                .output()
                .unwrap(),
            code,
        )
    };
    let diag = check("certify", 1);
    assert_eq!(diag[0]["code"], "JS_CERTIFICATE");
    assert!(diag[0]["message"].as_str().unwrap().contains("import-free"));
    assert_eq!(check("elaborate", 2)[0]["code"], "CLI_LEAN");
    assert_eq!(fs::read(&path).unwrap(), original);
    fs::write(&path, b"{}").unwrap();
    assert_eq!(check("elaborate", 1)[0]["code"], "CLI_STALE");
    assert_eq!(fs::read(&path).unwrap(), b"{}");
    assert_eq!(fs::read_dir(root.join("out")).unwrap().count(), 1);
}

#[test]
fn no_lean_success_is_inferred_from_a_fresh_unary_translation() {
    let dir = project();
    let root = dir.path();
    fs::write(
        root.join("src/main.ts"),
        "import type { Flag } from './dep.js'; export function g(x: Flag) { return !x; }",
    )
    .unwrap();
    fs::write(root.join("src/dep.ts"), "export type Flag = boolean;").unwrap();
    let receipt = run(root, "translate", &["-o", "out"], 0);
    let digest = receipt["digest"].as_str().unwrap();
    let args = ["-o", "out", "--expect", digest];
    let path = root.join(format!("out/{digest}.json"));
    let bytes = fs::read(&path).unwrap();
    let missing = command(root, "certify", &args)
        .env("LEAN", root.join("missing-lean"))
        .output()
        .unwrap();
    assert_eq!(result(missing, 2)[0]["code"], "CLI_LEAN");
    #[cfg(unix)]
    {
        let noop = command(root, "certify", &args)
            .env("LEAN", "/bin/true")
            .output()
            .unwrap();
        assert_eq!(result(noop, 2)[0]["code"], "CLI_LEAN");
    }
    fs::create_dir(root.join("served")).unwrap();
    let mut deployed = args.to_vec();
    deployed.extend(["--deployed", "served"]);
    assert_eq!(run(root, "certify", &deployed, 1)[0]["code"], "CLI_STALE");
    assert_eq!(fs::read(&path).unwrap(), bytes);
    fs::write(&path, b"{}").unwrap();
    assert_eq!(run(root, "certify", &args, 1)[0]["code"], "CLI_STALE");
    assert_eq!(fs::read(&path).unwrap(), b"{}");
}
