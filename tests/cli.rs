use std::fs::{self, File};
use std::io::Write;
use std::process::{Command, Output, Stdio};

const SOURCE: &str = "export function flip(x: boolean): boolean { return !x; }";

fn leaner() -> Command {
    Command::new(env!("CARGO_BIN_EXE_leaner"))
}

fn stdin(args: &[&str], input: &[u8]) -> Output {
    let mut child = leaner()
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}

fn failure(result: Output, exit: i32, code: &str, file: &str, (line, column): (usize, usize)) {
    assert_eq!(result.status.code(), Some(exit), "{result:?}");
    assert!(result.stdout.is_empty());
    let diagnostics: Vec<serde_json::Value> = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0]["code"], code, "{diagnostics:?}");
    assert_eq!(diagnostics[0]["fileName"], file);
    assert_eq!(diagnostics[0]["line"], line);
    assert_eq!(diagnostics[0]["column"], column);
}

#[test]
fn accepts_stdin_and_distinguishes_usage_io_and_translation_errors() {
    let result = stdin(&["--namespace=Demo", "-o", "-", "-"], SOURCE.as_bytes());
    assert!(result.status.success(), "{result:?}");
    assert!(result.stderr.is_empty());
    assert!(
        String::from_utf8(result.stdout)
            .unwrap()
            .contains("namespace Demo\n")
    );
    let repeated = leaner()
        .args(["--json", "-o", "a", "--output=b", "-"])
        .output()
        .unwrap();
    failure(repeated, 2, "CLI_USAGE", "leaner", (1, 1));
    failure(
        stdin(&["--json", "-"], &[0xff]),
        2,
        "CLI_IO",
        "stdin.ts",
        (1, 1),
    );
    failure(
        stdin(&["--json", "--numbers", "reject", "-"], b"const n = 1;"),
        1,
        "L200",
        "stdin.ts",
        (1, 11),
    );
}

#[test]
fn aliases_and_redirected_input_cannot_be_clobbered() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input.ts");
    fs::write(&input, SOURCE).unwrap();
    #[cfg(unix)]
    let alias = {
        fs::hard_link(&input, dir.path().join("alias.ts")).unwrap();
        "alias.ts"
    };
    #[cfg(not(unix))]
    let alias = "./input.ts";
    for path in ["input.ts", "-"] {
        let result = leaner()
            .current_dir(dir.path())
            .args(["--json", path, "-o", alias])
            .stdin(File::open(&input).unwrap())
            .output()
            .unwrap();
        failure(result, 2, "CLI_IO", alias, (1, 1));
    }
    assert_eq!(fs::read_to_string(&input).unwrap(), SOURCE);
}

#[test]
fn checks_exact_bytes_and_preserves_existing_output_on_failure() {
    let dir = tempfile::tempdir().unwrap();
    let input = dir.path().join("input.ts");
    let output = dir.path().join("out.lean");
    fs::write(&input, SOURCE).unwrap();
    let translate = || {
        let mut cmd = leaner();
        cmd.current_dir(dir.path())
            .args(["--json", "input.ts", "-o", "out.lean"]);
        cmd
    };
    let check = || translate().arg("--check").output().unwrap();
    failure(check(), 1, "CLI_STALE", "out.lean", (1, 1));
    assert!(!output.exists());
    fs::write(&output, "stale").unwrap();
    let result = translate().output().unwrap();
    assert!(result.status.success(), "{result:?}");
    assert!(result.stdout.is_empty() && result.stderr.is_empty());
    assert!(check().status.success());
    let stale = fs::read_to_string(&output).unwrap() + "\n";
    fs::write(&output, &stale).unwrap();
    failure(check(), 1, "CLI_STALE", "out.lean", (1, 1));
    let no_lean = translate()
        .args(["--check", "--verify"])
        .env("LEAN", dir.path().join("missing-lean"))
        .output()
        .unwrap();
    failure(no_lean, 2, "CLI_LEAN", "out.lean", (1, 1));
    let no_checker = translate()
        .env("LEANER_TYPESCRIPT", dir.path().join("missing-typescript"))
        .output()
        .unwrap();
    failure(no_checker, 2, "CLI_TYPESCRIPT", "input.ts", (1, 1));
    fs::write(&input, "function invalid(").unwrap();
    let invalid = translate().output().unwrap();
    failure(invalid, 1, "TS1005", "input.ts", (1, 18));
    assert_eq!(fs::read_to_string(output).unwrap(), stale);
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}
