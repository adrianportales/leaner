use leaner::{CompileOptions, compile_javascript_modules};
use std::{fs, process::Command};

const MAIN: &str = include_str!("../examples/javascript/modules/main.js");
const API: &str = include_str!("../examples/javascript/modules/lib/api.js");
const RATES: &str = include_str!("../examples/javascript/modules/rates.js");

#[test]
fn static_links_are_discovered_from_executable_source() {
    let files = [("main.js", MAIN), ("lib/api.js", API), ("rates.js", RATES)];
    let options = CompileOptions::default();
    let bundle = compile_javascript_modules("main.js", &files, &options).unwrap();
    assert_eq!(
        bundle
            .modules
            .iter()
            .map(|s| s.path.as_str())
            .collect::<Vec<_>>(),
        ["main.js", "lib/api.js", "rates.js"]
    );
    assert_eq!(bundle.requests.len(), 2);
    assert_eq!(bundle.requests[1].importer, "lib/api.js");
    assert_eq!(bundle.requests[1].specifier, "../rates.js");
    assert_eq!(bundle.requests[1].resolved, "rates.js");
    assert!(bundle.code.contains("def «invoice»"));
    assert!(bundle.code.contains("def «base»"));
    assert!(!bundle.code.contains("def «twice»"));
    let reordered = [
        files[2],
        ("unused.js", "this is not javascript"),
        files[1],
        files[0],
    ];
    assert_eq!(
        bundle,
        compile_javascript_modules("main.js", &reordered, &options).unwrap()
    );
    for changed in [RATES.replace("2n", "3n"), format!("{RATES}\n")] {
        let edited = compile_javascript_modules(
            "main.js",
            &[files[0], files[1], ("rates.js", &changed)],
            &options,
        )
        .unwrap();
        assert_eq!(edited.modules[0], bundle.modules[0]);
        assert_eq!(edited.requests, bundle.requests);
        assert_ne!(edited.modules[2], bundle.modules[2]);
        assert_ne!(edited.code, bundle.code);
    }
}

#[test]
fn linking_rejects_missing_or_ambiguous_inputs_even_for_unused_bindings() {
    let options = CompileOptions::default();
    let missing = compile_javascript_modules(
        "main.js",
        &[("main.js", MAIN), ("lib/api.js", API)],
        &options,
    )
    .unwrap_err();
    assert_eq!(missing[0].file_name, "lib/api.js");
    assert!(missing[0].message.contains("main.js -> lib/api.js"));
    assert!(missing[0].message.contains("../rates.js"));
    for request in [
        "../escape.js",
        "./sub/../../escape.js",
        "node:fs",
        "./dep",
        "/dep.js",
        "./dep.js?x",
        "./%64ep.js",
        "pkg",
        "./dep.js#v",
        "./x//dep.js",
    ] {
        let root = format!("import '{request}'; export const f = x => x;");
        let err = compile_javascript_modules("a.js", &[("a.js", &root), ("dep.js", "")], &options)
            .unwrap_err();
        assert_eq!(err[0].code, "JS_LINK", "{request}");
    }
    for files in [
        [("a.js", MAIN), ("a.js", MAIN)],
        [("a.js", MAIN), ("../a.js", "")],
        [
            (
                "a.js",
                "import {privateFn} from './b.js'; export const k = 1;",
            ),
            ("b.js", "function privateFn() {}"),
        ],
        [
            ("a.js", "import './b.js'; function privateFn() {}"),
            ("b.js", "import {privateFn} from './a.js';"),
        ],
        [
            ("a.js", "export {g} from './b.js';"),
            ("b.js", "export {g} from './a.js';"),
        ],
        [
            ("a.js", "export {g} from './b.js';"),
            ("b.js", "export {h as g} from './b.js';"),
        ],
    ] {
        let err = compile_javascript_modules("a.js", &files, &options).unwrap_err();
        assert_eq!(err[0].code, "JS_LINK", "{files:?}");
    }
}

#[test]
fn imports_cannot_expose_uninitialized_or_effectful_top_level_state() {
    let options = CompileOptions::default();
    for (root, dependency) in [
        (
            "import {g} from './b.js'; export default g;",
            "export const g = 2n;",
        ),
        ("import './b.js'; export const k = 1;", "throw 0;"),
        ("import './b.js'; export const k = 1;", "export let g = 2n;"),
        ("import * as lib from './b.js'; export const k = 1;", ""),
        (
            "import './b.js' with { type: 'json' }; export const k = 1;",
            "",
        ),
        ("export * from './b.js';", "export const g = 2n;"),
        ("export const f = () => import('./b.js');", ""),
        (
            "import {g} from './b.js'; export const k = () => ++g;",
            "export const g = 2n;",
        ),
    ] {
        let err =
            compile_javascript_modules("a.js", &[("a.js", root), ("b.js", dependency)], &options)
                .unwrap_err();
        assert_eq!(err[0].code, "JS_UNSUPPORTED", "{root} {dependency}");
    }
    for (dependency, code) in [
        ("export function g(", "JS_SYNTAX"),
        ("export const g = () => x;", "JS_FREE"),
    ] {
        let err = compile_javascript_modules(
            "a.js",
            &[("a.js", "export {g} from './b.js';"), ("b.js", dependency)],
            &options,
        )
        .unwrap_err();
        assert_eq!(err[0].file_name, "b.js");
        assert!(err[0].message.contains("a.js -> b.js"));
        assert_eq!(err[0].code, code);
    }
}

#[test]
fn cli_checks_transitive_freshness_and_protects_each_input() {
    let tmp = tempfile::tempdir().unwrap();
    for (file, data) in [("main.js", MAIN), ("barrel.js", API), ("rates.js", RATES)] {
        fs::write(tmp.path().join(file), data).unwrap();
    }
    let run = |target, args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_leaner"))
            .current_dir(tmp.path())
            .args([
                "--json",
                "main.js",
                "--module",
                "lib/api.js=barrel.js",
                "--module",
                "rates.js=rates.js",
                "-o",
                target,
            ])
            .args(args)
            .output()
            .unwrap()
    };
    let first = run("Generated.lean", &[]);
    assert!(first.status.success(), "{first:?}");
    let old = fs::read(tmp.path().join("Generated.lean")).unwrap();
    assert!(run("Generated.lean", &["--check"]).status.success());
    assert_eq!(run("rates.js", &[]).status.code(), Some(2));
    assert_eq!(
        fs::read_to_string(tmp.path().join("rates.js")).unwrap(),
        RATES
    );
    assert_eq!(run("Generated.lean", &["--certify"]).status.code(), Some(2));
    fs::write(tmp.path().join("rates.js"), RATES.replace("2n", "4n")).unwrap();
    let stale = run("Generated.lean", &["--check"]);
    assert_eq!(stale.status.code(), Some(1));
    assert!(
        String::from_utf8(stale.stderr)
            .unwrap()
            .contains("CLI_STALE")
    );
    fs::write(tmp.path().join("rates.js"), "throw 'error';").unwrap();
    assert_eq!(run("Generated.lean", &[]).status.code(), Some(1));
    assert_eq!(fs::read(tmp.path().join("Generated.lean")).unwrap(), old);
}
