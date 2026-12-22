use leaner::javascript_heap_certificate;
use leaner::{CompileOptions, NumberMode, compile_javascript, compile_javascript_heap};
use std::fs;
use std::process::Command;

fn heap(source: &str) -> String {
    compile_javascript_heap(source, &CompileOptions::default()).unwrap()
}

#[test]
fn reference_examples_match_their_exact_inputs() {
    check_example("references", "References");
    check_example("transfer", "Transfer");
}

fn check_example(file: &str, namespace: &str) {
    let path = format!("examples/javascript/{file}.js");
    let output = format!("examples/javascript/{namespace}.lean");
    let source = fs::read_to_string(&path).unwrap();
    let expected = fs::read_to_string(&output).unwrap();
    let opts = CompileOptions {
        namespace: namespace.into(),
        ..Default::default()
    };
    assert_eq!(compile_javascript_heap(&source, &opts).unwrap(), expected);
    let out = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .args([
            "--heap",
            "--namespace",
            namespace,
            "--check",
            &path,
            "-o",
            &output,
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
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out.stderr).contains("JS_CERTIFICATE"));
}

#[test]
fn checked_heap_examples_bind_the_complete_source_and_actual_entry() {
    let pixel = fs::read_to_string("examples/javascript/pixel.js").unwrap();
    let opts = CompileOptions {
        namespace: "CertifiedPixel".into(),
        ..Default::default()
    };
    let generated = javascript_heap_certificate(&pixel, &opts).unwrap();
    assert_eq!(
        generated,
        fs::read_to_string("examples/javascript/CertifiedPixel.lean").unwrap()
    );
    // Different comments are valid programs with distinct source witnesses.
    let changed = pixel.replace("Four", "Five");
    let proof = javascript_heap_certificate(&changed, &opts).unwrap();
    assert_ne!(generated, proof);
    assert_eq!(
        generated
            .split_once("theorem pixelOffset_result")
            .unwrap()
            .1,
        proof.split_once("theorem pixelOffset_result").unwrap().1
    );
    for (name, namespace) in [
        ("update", "CertifiedUpdate"),
        ("twice", "CertifiedClosure"),
        ("compute", "CertifiedDivision"),
        ("negate", "CertifiedNegate"),
    ] {
        let opts = CompileOptions {
            namespace: namespace.into(),
            ..Default::default()
        };
        let source = fs::read_to_string(format!("examples/javascript/{name}.js")).unwrap();
        let proof = javascript_heap_certificate(&source, &opts).unwrap();
        assert_eq!(
            proof,
            fs::read_to_string(format!("examples/javascript/{namespace}.lean")).unwrap()
        );
        let plain = compile_javascript_heap(&source, &opts).unwrap();
        let body = plain
            .split_once("\n\n")
            .unwrap()
            .1
            .rsplit_once("\nend ")
            .unwrap()
            .0;
        assert!(proof.contains(body));
        for changed in [
            source.replace("export ", "export /* changed */ "),
            source.replace('\n', "\r\n"),
            format!("{source};"),
        ] {
            assert_eq!(
                javascript_heap_certificate(&changed, &opts).unwrap_err()[0].code,
                "JS_CERTIFICATE"
            );
        }
    }
    for (token, expected) in [
        ("+", "add"),
        ("-", "sub"),
        ("*", "mul"),
        ("/", "div"),
        ("%", "rem"),
    ] {
        let source = format!("export function compute(a, b) {{\n    return a {token} b;\n}}\n");
        let proof = javascript_heap_certificate(&source, &Default::default()).unwrap();
        assert!(proof.contains(&format!(".{expected} ts_program «compute»")));
        assert_eq!(
            proof.contains("theorem compute_zero"),
            matches!(token, "/" | "%")
        );
    }
}

#[test]
fn a_heap_certificate_failure_cannot_publish_unverified_source() {
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("Previous.lean");
    fs::write(&file, "previous").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .args([
            "--heap",
            "--certify",
            "--json",
            "examples/javascript/update.js",
            "-o",
        ])
        .arg(&file)
        .env("LEAN", root.path().join("missing-lean"))
        .output()
        .unwrap();
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    assert!(String::from_utf8_lossy(&out.stderr).contains("CLI_LEAN"));
    assert_eq!(fs::read_to_string(&file).unwrap(), "previous");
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

#[test]
fn await_is_classified_per_module_and_only_in_the_immediate_body() {
    use leaner::compile_javascript_heap_modules as link;
    let source = "export async function f(){return await 0;}";
    assert!(!heap(source).contains("asyncMain := true"));
    assert!(heap("for await(const x of []){}").contains("asyncMain := true"));
    let units = [
        ("main.mjs", "import './ready.mjs';import './plain.mjs';"),
        ("ready.mjs", "if(false){await 0}"),
        ("plain.mjs", source),
    ];
    let bundle = link("main.mjs", &units, &Default::default()).unwrap();
    assert!(bundle.code.contains("requests := [1, 2], hasTLA := false"));
    assert_eq!(bundle.code.matches("hasTLA := true").count(), 1);
    assert_eq!(bundle.code.matches("hasTLA := false").count(), 2);
}

#[test]
fn live_graph_is_closed_deterministic_and_preserves_binding_identity() {
    use leaner::compile_javascript_heap_modules as link;
    let units = [
        (
            "main.js",
            "import {x} from './both.js';export const f=()=>x;",
        ),
        ("both.js", "export * from './a.js';export * from './b.js';"),
        ("a.js", "export {v as x} from './v.js';"),
        ("b.js", "import {v} from './v.js';export {v as x};"),
        ("v.js", "export let v=10; v++;"),
        ("unreachable.js", "syntax error"),
    ];
    let opts = CompileOptions::default();
    let bundle = link("main.js", &units, &opts).unwrap();
    assert_eq!(bundle.modules.len(), 5);
    assert_eq!(bundle.requests.len(), 5);
    assert!(!bundle.code.contains("syntax error"));
    assert!(bundle.code.contains("order := [4, 2, 3, 1, 0]"));
    let mut reversed = units;
    reversed.reverse();
    assert_eq!(link("main.js", &reversed, &opts).unwrap(), bundle);
    let mut conflict = units;
    conflict[3].1 = "export const x=10;";
    let error = link("main.js", &conflict, &opts).unwrap_err();
    assert_eq!(error[0].code, "JS_LINK");
    assert!(error[0].message.contains("Ambiguous"));
    // An ambiguous star name does not by itself prevent linking.
    conflict[0].1 = "import * as ns from './both.js';export const f=()=>Object.keys(ns);";
    assert!(link("main.js", &conflict, &opts).is_ok());
}

#[test]
fn live_graph_checks_unused_requests_and_protects_module_boundaries() {
    use leaner::compile_javascript_heap_modules as link;
    let opts = CompileOptions::default();
    for (main, dep) in [
        ("import {missing} from './dep.js';", "export default 0;"),
        (
            "export {foo} from './dep.js';",
            "export {foo} from './main.js';",
        ),
        ("export * from './dep.js';", "export * from './absent.mjs';"),
        ("import './dep.js';", "import '../external.js';"),
        ("import './dep.js';", "import 'built-in';"),
    ] {
        let failure = link("main.js", &[("main.js", main), ("dep.js", dep)], &opts).unwrap_err();
        assert_eq!(failure[0].code, "JS_LINK");
        assert!(failure[0].message.contains("Import chain: main.js"));
    }
    let duplicate = [("main.js", ""), ("main.js", "")];
    assert_eq!(
        link("main.js", &duplicate, &opts).unwrap_err()[0].code,
        "JS_LINK"
    );
    let mut bad = opts;
    bad.numbers = NumberMode::Int;
    assert_eq!(
        link("main.js", &[], &bad).unwrap_err()[0].code,
        "JS_NUMBERS"
    );
}

#[test]
fn dynamic_imports_are_closed_and_separate_from_static_requests() {
    use leaner::compile_javascript_heap_modules as link;
    let opts = CompileOptions::default();
    let mut files = [
        ("main.js", "export function f(){return import('./a.js')}"),
        ("a.js", "import './sub/b.mjs'; export const n=1;"),
        ("sub/b.mjs", ""),
        ("never.js", "not valid!"),
    ];
    let bundle = link("main.js", &files, &opts).unwrap();
    assert_eq!(bundle.modules.len(), 3);
    assert_eq!(bundle.requests.len(), 1);
    assert_eq!(bundle.requests[0].importer, "a.js");
    assert_eq!(bundle.requests[0].resolved, "sub/b.mjs");
    assert!(bundle.code.contains("order := [0]"));
    assert!(bundle.code.contains(".dynamicImport 0"));
    assert!(!bundle.code.contains("never.js"));
    files[0].1 = "export function f(path){return import(path)}";
    let all = link("main.js", &files, &opts).unwrap();
    assert_eq!(all.modules.len(), 4);
    assert!(all.code.contains("loadError := some .syntaxError"));
    let mut reversed = files;
    reversed.reverse();
    assert_eq!(link("main.js", &reversed, &opts).unwrap(), all);
    files[0].1 = "import './never.js'; export function f(path){return import(path)}";
    assert_eq!(
        link("main.js", &files, &opts).unwrap_err()[0].code,
        "JS_SYNTAX"
    );
    files[0].1 = "export function f(){return import('./missing.js')}";
    assert_eq!(link("main.js", &files, &opts).unwrap().modules.len(), 1);
    assert!(heap("export function f(){return import('./main.js')}").contains(".dynamicImport 0"));
}

#[test]
fn only_the_heap_linker_accepts_explicit_json_dependencies() {
    use leaner::{compile_javascript_heap_modules as link, compile_javascript_modules as local};
    let opts = CompileOptions::default();
    let mut files = [
        ("main.js", "import v from './d.json' with {type:'json'};"),
        ("d.json", "{\"x\":1}"),
    ];
    let json = link("main.js", &files, &opts).unwrap();
    assert!(json.code.contains(".jsonModule 1"));
    assert_eq!(json.requests[0].resolved, "d.json");
    assert_eq!(
        local("main.js", &files, &opts).unwrap_err()[0].code,
        "JS_LINK"
    );
    assert_eq!(
        link("d.json", &files, &opts).unwrap_err()[0].code,
        "JS_LINK"
    );
    for text in [
        "import v from './d.json'",
        "import {x} from './d.json' with {type:'json'}",
        "import v from './d.json' with {type:'bogus'}",
        "export * from './d.json' with {type:'json',foo:'bar'}",
        "import './main.js' with {type:'json'}",
    ] {
        files[0].1 = text;
        assert_eq!(
            link("main.js", &files, &opts).unwrap_err()[0].code,
            "JS_LINK"
        );
    }
}

#[test]
fn scripts_are_explicit_and_preserve_the_module_apis() {
    use leaner::compile_javascript_script as script;
    let opts = CompileOptions::default();
    let sloppy = "function f(x,x){with(this){return arguments[1]+x}}";
    let lean = script(sloppy, &opts).unwrap();
    assert!(lean.contains("script := true"));
    assert!(lean.contains(".mapped [\"x\", \"x\"]"));
    assert!(lean.contains(".openWith"));
    assert_eq!(lean.matches("strict := false").count(), 2);
    assert!(lean.contains("def «f»"));
    assert_eq!(
        compile_javascript_heap(sloppy, &opts).unwrap_err()[0].code,
        "JS_SYNTAX"
    );
    assert_eq!(
        compile_javascript(sloppy, &opts).unwrap_err()[0].code,
        "JS_SYNTAX"
    );
    let nested = "function f(x){'use strict';return ()=>arguments[0]}";
    let strict = script(nested, &opts).unwrap();
    assert_eq!(strict.matches("strict := false").count(), 1);
    assert!(strict.contains(".actuals"));
    assert!(!strict.contains(".mapped"));
    for invalid in [
        "'use strict';with({}){}",
        "function f(){'use strict';delete x}",
        "function f(x,x){'use strict'}",
        "var x; let x;",
        "await 0",
        "import.meta",
        "export const a=3",
    ] {
        assert_eq!(script(invalid, &opts).unwrap_err()[0].code, "JS_SYNTAX");
    }
    let duplicate = script("function f(){} function f(){}", &opts).unwrap();
    assert_eq!(duplicate.matches("def «f»").count(), 1);
    let mut no_js = opts;
    no_js.numbers = NumberMode::Reject;
    assert_eq!(script("1", &no_js).unwrap_err()[0].code, "JS_NUMBERS");
}

#[test]
fn script_cli_accepts_an_explicit_goal_and_keeps_certificate_requirements() {
    use leaner::compile_javascript_script as script;
    let root = tempfile::tempdir().unwrap();
    let file = root.path().join("input.js");
    let js = "var x=1;function f(){return this.x};f()";
    fs::write(&file, js).unwrap();
    let expected = script(js, &Default::default()).unwrap();
    for args in [&["--script"][..], &["--script", "--heap"]] {
        let result = Command::new(env!("CARGO_BIN_EXE_leaner"))
            .args(args)
            .arg(&file)
            .output()
            .unwrap();
        assert!(
            result.status.success(),
            "{}",
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, expected.as_bytes());
    }
    for flag in ["--certify", "--module=x.js=missing.js"] {
        let result = Command::new(env!("CARGO_BIN_EXE_leaner"))
            .args(["--script", flag])
            .arg(&file)
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(2));
        assert!(result.stdout.is_empty());
    }
}

#[test]
fn constructor_inventory_preserves_boundaries_and_never_runs_the_source() {
    let src = r#"
        const fn = Function("x", "return x * 2");
        Function("x", "return x * 2");
        Function("/*", "*/) {");
        Function("process.exit(99)")();
        const f = function Function(s) {return s};
        f("return 0");
    "#;
    let code = heap(src);
    assert_eq!(code.matches("owner := 0").count(), 3);
    assert_eq!(code.matches("split := 1, entry := some").count(), 1);
    assert_eq!(code.matches("split := 2, entry := none").count(), 1);
    assert!(code.contains("function anonymous(x\\n) {\\nreturn x * 2\\n}"));
    // The same text with different splits cannot reuse a parse result.
    let alt = heap(r#"Function("", "/*\n) {\n*/return 1");Function("\n) {\n/*", "*/return 1");"#);
    assert!(alt.contains("split := 0, entry := some"));
    assert!(alt.contains("split := 7, entry := none"));
    assert!(!heap("export function f(x){return Function(x)}").contains("fragments :="));
    let bomb = format!("const a = [{}]; Function(...a)", "0,".repeat(4097));
    assert!(!heap(&bomb).contains("fragments :="));
    assert!(!heap("const a=b,b=a;Function(a)").contains("fragments :="));
}

#[test]
fn imports_in_constructor_bodies_use_the_defining_logical_module() {
    use leaner::compile_javascript_heap_modules as link;
    let opts = CompileOptions::default();
    let files = [
        ("main.js", "export {f} from './nested/a.js'"),
        (
            "nested/a.js",
            r#"export const f=Function("return import('./b.js')")"#,
        ),
        ("nested/b.js", "export const x=7;"),
        ("b.js", "not used"),
    ];
    let bundle = link("main.js", &files, &opts).unwrap();
    assert_eq!(bundle.modules.len(), 3);
    assert!(bundle.code.contains("owner := 1"));
    assert!(bundle.code.contains(".dynamicImport 1"));
    assert!(bundle.code.contains("source := some (3, 0,"));
    assert_eq!(bundle.requests.len(), 1);
}

#[test]
fn eval_sources_are_closed_and_checked_in_the_selected_context() {
    let src = r#"export function f() {
        let local=5;
        const call = eval;
        eval("with({x:2})x");
        call("with({x:2})x");
        return eval("local");
    }"#;
    let code = heap(src);
    assert_eq!(code.matches(".callEval (some 1)").count(), 2);
    assert_eq!(code.matches("goal := .strictEval").count(), 2);
    assert_eq!(code.matches("goal := .eval").count(), 2);
    assert_eq!(
        code.matches("entry := none, goal := .strictEval").count(),
        1
    );
    assert!(!code.contains("entry := none, goal := .eval"));
    assert!(heap(r#"eval("super()")"#).contains("superCall := true"));
    assert!(heap(r#"eval("new.target")"#).contains("newTarget := true"));
    assert!(heap(r##"eval("this.#k")"##).contains("privateNames := [\"#k\"]"));
    assert!(heap(r#"eval("arguments")"#).contains("arguments := true"));
    assert!(!heap(r#"eval?.("x")"#).contains(".callEval"));
    assert!(!heap(r#"(0,eval)("x")"#).contains(".callEval"));
    assert!(!heap(r#"function f(x){return eval(x)}"#).contains("fragments :="));
    assert!(!heap(r#"export const text="eval('process.exit(1)')""#).contains("fragments :="));
    assert!(heap(r#"eval("process.exit(99)")"#).contains("goal := .eval"));
}

#[test]
fn direct_sloppy_eval_allocates_an_environment_only_in_its_own_activation() {
    use leaner::compile_javascript_script;
    let opts = CompileOptions::default();
    let code = compile_javascript_script(
        r#"function outer(a){function nested(){eval("var x = 1")}return a}"#,
        &opts,
    )
    .unwrap();
    assert_eq!(code.matches(".evalScope ").count(), 1);
    assert!(code.contains(r#".evalVars [] ["x"] []"#));
    assert!(code.contains(".scriptScope"));
    let settings = compile_javascript_script(
        r#"function f(a=eval("var b=1")){eval("var y=2");return a}"#,
        &opts,
    )
    .unwrap();
    assert_eq!(settings.matches(".evalScope ").count(), 2);
    assert!(settings.contains(r#".evalScope ["arguments"] ["a"]"#));
    assert_eq!(
        compile_javascript_script(r#"function plain(){var n=3;return ()=>n}"#, &opts)
            .unwrap()
            .matches(".evalScope ")
            .count(),
        0
    );
}
