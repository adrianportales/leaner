//! Exercise the public library and a relocated CLI under identical options.
use leaner::{CompileOptions, NumberMode, compile};
use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn installed_cli_matches_the_library_from_an_unrelated_directory() {
    let scratch = tempfile::tempdir().unwrap();
    let cwd = scratch.path().join("unrelated");
    let bin = scratch.path().join("安装 bin");
    fs::create_dir(&cwd).unwrap();
    fs::create_dir(&bin).unwrap();
    let exe = bin.join(format!("leaner{}", std::env::consts::EXE_SUFFIX));
    let installed = std::env::var_os("LEANER_INSTALLED_CLI");
    let build = Path::new(env!("CARGO_BIN_EXE_leaner"));
    let cli = match &installed {
        Some(path) => Path::new(path),
        None => {
            fs::copy(build, &exe).unwrap();
            &exe
        }
    };
    let checker = std::env::var_os("LEANER_TYPESCRIPT").unwrap_or_else(|| {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("node_modules/typescript")
            .into_os_string()
    });
    let file = "entrée.ts";
    for (source, mode, numbers) in [
        (include_str!("../examples/Numbers.ts"), "js", NumberMode::Js),
        ("const n = 42;", "int", NumberMode::Int),
        ("const n = 42;", "reject", NumberMode::Reject),
        (
            "const s = '🚀'; const n: boolean = s;",
            "js",
            NumberMode::Js,
        ),
    ] {
        let options = CompileOptions {
            file_name: file.into(),
            namespace: "Installed".into(),
            numbers,
        };
        fs::write(cwd.join(file), source).unwrap();
        let result = Command::new(cli)
            .current_dir(&cwd)
            .env_remove("LEAN_PATH")
            .env("LEANER_TYPESCRIPT", &checker)
            .args([
                "--json",
                "--namespace",
                "Installed",
                "--numbers",
                mode,
                file,
            ])
            .output()
            .unwrap();
        match compile(source, &options) {
            Ok(code) => {
                assert!(result.status.success(), "{result:?}");
                assert!(result.stderr.is_empty());
                assert_eq!(result.stdout, code.as_bytes());
            }
            Err(diagnostics) => {
                assert_eq!(result.status.code(), Some(1), "{result:?}");
                assert!(result.stdout.is_empty());
                let actual: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
                assert_eq!(actual, serde_json::to_value(diagnostics).unwrap());
            }
        }
    }
    assert_eq!(fs::read_dir(&cwd).unwrap().count(), 1);
}
