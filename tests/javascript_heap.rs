use leaner::{CompileOptions, NumberMode, compile_javascript, compile_javascript_heap};
use std::fs;
use std::process::Command;

fn heap(source: &str) -> String {
    compile_javascript_heap(source, &CompileOptions::default()).unwrap()
}

#[test]
fn reference_examples_match_their_exact_inputs() {
    let path = "examples/javascript/references.js";
    let source = fs::read_to_string(path).unwrap();
    let expected = fs::read_to_string("examples/javascript/References.lean").unwrap();
    let opts = CompileOptions {
        namespace: "References".into(),
        ..Default::default()
    };
    assert_eq!(compile_javascript_heap(&source, &opts).unwrap(), expected);
    let out = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .args([
            "--heap",
            "--namespace",
            "References",
            "--check",
            path,
            "-o",
            "examples/javascript/References.lean",
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.stdout.is_empty());
    assert!(out.stderr.is_empty());
}

#[test]
fn reference_output_is_deterministic_and_escapes_foreign_names() {
    let s = r#"const π = (x = "\uD800") => ({["'"]: x, [`k`]: 1e999});
        export {π as "odd\u000A\"»\n#eval 123", π as ts_program};"#;
    let code = heap(s);
    assert_eq!(code, heap(s));
    assert_ne!(code, heap(&format!("{s}\n")));
    assert!(code.contains("import Leaner.Source.Heap"));
    assert!(code.contains("(.string [55296])"));
    assert!(code.contains("0x7ff0000000000000"));
    assert!(!code.contains("#eval"));
    assert!(!code.contains("«ts_program»"));
    assert!(code.contains("Char.ofNat 960"));
}

#[test]
fn heap_mode_keeps_compatibility_and_certificate_contracts_distinct() {
    let source = "export function f(a,b){return a+b;}";
    assert!(
        compile_javascript(source, &CompileOptions::default())
            .unwrap()
            .contains("Leaner.Source.Local.Stmt")
    );
    assert!(heap(source).contains("Leaner.Source.Heap.State"));
    let opts = CompileOptions {
        numbers: NumberMode::Int,
        ..Default::default()
    };
    assert_eq!(
        compile_javascript_heap(source, &opts).unwrap_err()[0].code,
        "JS_NUMBERS"
    );
    for (s, code) in [
        ("function f(x,x){}", "JS_SYNTAX"),
        ("export function bad( {", "JS_SYNTAX"),
        ("import {x} from './missing.js'", "JS_LINK"),
    ] {
        assert_eq!(
            compile_javascript_heap(s, &CompileOptions::default()).unwrap_err()[0].code,
            code
        );
    }
    let out = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .args(["--certify", "--heap", "-"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn parsing_untrusted_modules_does_not_run_their_initializers() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("untouched");
    let src = format!(
        "process.exit(1); require('fs').writeFileSync({:?}, 'bad'); export default 5;",
        file
    );
    let code = heap(&src);
    assert!(!file.exists());
    assert!(code.contains(".call 2"));
    assert!(code.contains(".moduleEnd"));
}

#[test]
fn compiler_rejects_adversarial_nesting_without_a_stack_overflow() {
    let source = format!("export default {}0{};", "[".repeat(400), "]".repeat(400));
    assert_eq!(
        compile_javascript_heap(&source, &CompileOptions::default()).unwrap_err()[0].code,
        "L003"
    );
}
