use leaner::{CompileOptions, NumberMode, compile_javascript};
use std::{fs, process::Command};

fn compile(source: &str) -> String {
    compile_javascript(source, &CompileOptions::default()).unwrap()
}

#[test]
fn parser_preserves_literal_bits_binding_names_and_source_identity() {
    let source = "export const $x = (π) => π ? 0xFF_FFn : 1e999;";
    let code = compile(source);
    assert!(code.contains("«ts_u24_78»"));
    assert!(code.contains("(.read \"π\")"));
    assert!(code.contains("(.bigint 65535)"));
    assert!(code.contains(".ofBits 0x7ff0000000000000"));
    assert_eq!(code, compile(source));
    assert_ne!(code, compile(&format!("{source}\n")));
    let options = CompileOptions {
        numbers: NumberMode::Int,
        ..Default::default()
    };
    assert_eq!(
        compile_javascript(source, &options).unwrap_err()[0].code,
        "JS_NUMBERS"
    );
}

#[test]
fn distinguishes_parse_errors_external_names_and_unsupported_forms() {
    for (source, expected) in [
        ("export function f(x,x) {}", "JS_SYNTAX"),
        ("export function f(x) { let x; }", "JS_SYNTAX"),
        ("export function f(x: number) {}", "JS_SYNTAX"),
        ("export const f = () => unknown;", "JS_FREE"),
        (
            "export const f = () => Number[MAX_VALUE];",
            "JS_UNSUPPORTED",
        ),
        (
            "export const f = Number => Number.MAX_VALUE;",
            "JS_UNSUPPORTED",
        ),
        (
            "export function f() { return 1; eval('0'); }",
            "JS_UNSUPPORTED",
        ),
        ("export const f = async x => x;", "JS_UNSUPPORTED"),
        ("export function* f() { yield 0; }", "JS_UNSUPPORTED"),
        (
            "export const f = () => { const a = 1; return a++; }",
            "JS_UNSUPPORTED",
        ),
        ("export const f = x => x &&= 1;", "JS_UNSUPPORTED"),
        (
            "import './run.js'; export const f = () => 0;",
            "JS_UNSUPPORTED",
        ),
        ("", "JS_EXPORT"),
    ] {
        let errors = compile_javascript(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, expected, "{source}: {errors:?}");
    }
    let error = &compile_javascript(
        "export function f(){\r\n/*🚀*/return x;}",
        &CompileOptions::default(),
    )
    .unwrap_err()[0];
    assert_eq!((error.line, error.column), (2, 14));
}

#[test]
fn module_mode_rejects_without_executing_or_overwriting_previous_output() {
    let temp = tempfile::tempdir().unwrap();
    let invoke = || {
        Command::new(env!("CARGO_BIN_EXE_leaner"))
            .current_dir(temp.path())
            .args(["--json", "input.mjs", "-o", "Output.lean"])
            .output()
            .unwrap()
    };
    let input = temp.path().join("input.mjs");
    let output = temp.path().join("Output.lean");
    let source = "export function f(x) { return !x; }";
    fs::write(&input, source).unwrap();
    let result = invoke();
    assert!(result.status.success(), "{result:?}");
    let expected = compile(source);
    assert_eq!(fs::read_to_string(&output).unwrap(), expected);
    fs::write(
        &input,
        format!("{source}\nprocess.getBuiltinModule('fs').writeFileSync('ran', 'yes');"),
    )
    .unwrap();
    let result = invoke();
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
    assert!(!temp.path().join("ran").exists());
    assert_eq!(fs::read_to_string(output).unwrap(), expected);
    let diagnostics: serde_json::Value = serde_json::from_slice(&result.stderr).unwrap();
    assert_eq!(diagnostics[0]["line"], 2);
    assert_eq!(diagnostics[0]["fileName"], "input.mjs");
}
