use leaner::{CompileOptions, NumberMode, compile};

#[test]
fn examples_are_byte_exact_and_do_not_include_the_input_path() {
    for (namespace, source, expected) in [
        (
            "Quota",
            include_str!("../examples/Quota.ts"),
            include_str!("../examples/Quota.lean"),
        ),
        (
            "Numbers",
            include_str!("../examples/Numbers.ts"),
            include_str!("../examples/Numbers.lean"),
        ),
        (
            "VSCode",
            include_str!("../examples/vscode/uint.ts"),
            include_str!("../examples/vscode/VSCodeUInt.lean"),
        ),
    ] {
        let options = CompileOptions {
            namespace: namespace.into(),
            file_name: "untrusted\nend Generated".into(),
            ..Default::default()
        };
        assert_eq!(compile(source, &options).unwrap(), expected, "{namespace}");
    }
}

#[test]
fn diagnostics_have_original_names_and_one_based_utf16_positions() {
    let options = CompileOptions {
        file_name: "fixture.ts".into(),
        ..Default::default()
    };
    let prefix = "const text = '🚀'; const ";
    let source = format!("// comment\r\n{prefix}flag: boolean = text;\u{2028}const n: string = 1;");
    let errors = compile(&source, &options).unwrap_err();
    assert_eq!(errors.len(), 2);
    assert!(
        errors
            .iter()
            .all(|d| d.file_name == "fixture.ts" && d.code == "TS2322")
    );
    assert_eq!(
        (errors[0].line, errors[0].column),
        (2, prefix.encode_utf16().count() + 1)
    );
    assert_eq!((errors[1].line, errors[1].column), (3, 7));
}

#[test]
fn number_modes_are_explicit_and_preserve_literal_spelling_checks() {
    let source = "const n = 1e-3000;";
    for (numbers, code) in [(NumberMode::Reject, "L200"), (NumberMode::Int, "L203")] {
        let options = CompileOptions {
            numbers,
            ..Default::default()
        };
        let errors = compile(source, &options).unwrap_err();
        assert_eq!(errors.len(), 1);
        assert_eq!(errors[0].code, code);
        assert_eq!((errors[0].line, errors[0].column), (1, 11));
    }
    let lean = compile(source, &CompileOptions::default()).unwrap();
    assert!(lean.contains("JS.Number.ofBits 0x0000000000000000"));
}

#[test]
fn cycles_and_indirect_reads_before_initialization_fail_closed() {
    for (source, code, position) in [
        ("function f(): bigint { return f(); }", "L300", (1, 31)),
        (
            "const x = f(); function f(): bigint { return g(); } const g = () => 3n;",
            "L301",
            (1, 7),
        ),
        ("const s = '\\ud800';", "L204", (1, 11)),
        ("// @ts-ignore\nconst b: boolean = 3;", "L101", (1, 1)),
    ] {
        let errors = compile(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors.len(), 1, "{source}");
        assert_eq!(errors[0].code, code);
        assert_eq!((errors[0].line, errors[0].column), position, "{source}");
    }
}

#[test]
fn deep_syntax_is_diagnosed_before_recursive_lowering() {
    let source = format!("const a = {}1n{};", "(".repeat(300), ")".repeat(300));
    let errors = compile(&source, &CompileOptions::default()).unwrap_err();
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].code, "L003");
    assert_eq!((errors[0].line, errors[0].column), (1, 1));
}

#[test]
fn shallow_forward_calls_resolve_in_dependency_order() {
    let mut source = String::new();
    for i in 0..100 {
        source.push_str(&format!(
            "function f{i}(): bigint {{ return f{}(); }}\n",
            i + 1
        ));
    }
    source.push_str("function f100(): bigint { return 1n; }");
    let code = compile(&source, &CompileOptions::default()).unwrap();
    assert!(code.find("def «f100»").unwrap() < code.find("def «f0»").unwrap());
}
