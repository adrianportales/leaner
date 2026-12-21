use leaner::{CompileOptions, compile_javascript_modules};
use std::{fs, process::Command};

const MAIN: &str = include_str!("../examples/javascript/modules/main.js");
const API: &str = include_str!("../examples/javascript/modules/lib/api.js");
const RATES: &str = include_str!("../examples/javascript/modules/rates.js");

#[test]
fn imported_rest_arguments_are_preserved_through_reexports() {
    let files = [
        (
            "main.js",
            "import {f} from './a.js';export function entry(){return f(1,2,3);}",
        ),
        ("a.js", "export {count as f} from './b.js';"),
        (
            "b.js",
            "export function count(x,...xs){return xs.length + arguments.length;}",
        ),
    ];
    let code = compile_javascript_modules("main.js", &files, &CompileOptions::default())
        .unwrap()
        .code;
    assert!(code.contains(".callArray") && code.contains(".drop (.stored \"#actual\") 1"));
    assert!(code.contains(".arrayLength (.stored \"#rest\")"));
}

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
        ("export * as ns from './b.js';", "export const g = 2n;"),
        ("export * from './b.js' with { type: 'json' };", ""),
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

#[test]
fn star_diamonds_preserve_binding_identity_and_request_order() {
    let files = [
        (
            "main.js",
            "export * from './a.js'; export * from './b.js'; export * from './a.js';",
        ),
        (
            "a.js",
            "export {f, rate, default as selected} from './base.js';",
        ),
        (
            "b.js",
            "import {f as g, rate as x} from './base.js'; export {g as f, x as rate, g as selected};",
        ),
        (
            "base.js",
            "export default function f(x) { return x * rate; } export {f}; export const rate = 2n;",
        ),
    ];
    let options = CompileOptions::default();
    let bundle = compile_javascript_modules("main.js", &files, &options).unwrap();
    for name in ["f", "rate", "selected"] {
        assert_eq!(bundle.code.matches(&format!("def «{name}»")).count(), 1);
    }
    assert!(!bundle.code.contains("def «default»"));
    assert_eq!(
        bundle
            .modules
            .iter()
            .map(|m| m.path.as_str())
            .collect::<Vec<_>>(),
        ["main.js", "a.js", "b.js", "base.js"]
    );
    assert_eq!(
        bundle
            .requests
            .iter()
            .map(|r| (r.importer.as_str(), r.resolved.as_str()))
            .collect::<Vec<_>>(),
        [
            ("main.js", "a.js"),
            ("main.js", "b.js"),
            ("main.js", "a.js"),
            ("a.js", "base.js"),
            ("b.js", "base.js")
        ]
    );
    let reordered = [
        files[3],
        files[1],
        ("unused.js", "throw 1;"),
        files[2],
        files[0],
    ];
    assert_eq!(
        bundle,
        compile_javascript_modules("main.js", &reordered, &options).unwrap()
    );
}

#[test]
fn star_conflicts_compare_defining_bindings_and_allow_explicit_overrides() {
    let files = [
        (
            "barrel.js",
            "export * from './a.js'; export * from './b.js';",
        ),
        (
            "a.js",
            "export {one as same, f as alias} from './origin.js'; export const count = 1n, ok = 2n;",
        ),
        (
            "b.js",
            "export {two as same, default as alias} from './origin.js'; export const count = 1n;",
        ),
        (
            "origin.js",
            "export const one = 1n, two = 1n; export function f() {} export default f;",
        ),
    ];
    let options = CompileOptions::default();
    let barrel = compile_javascript_modules("barrel.js", &files, &options).unwrap();
    assert!(barrel.code.contains("def «ok»"));
    // Different modules, equal values in the same module, and the separate
    // default-expression binding for f are all genuine conflicts.
    for name in ["count", "same", "alias"] {
        assert!(!barrel.code.contains(&format!("def «{name}»")));
    }
    let main = "export {same} from './a.js'; export * from './barrel.js'; export const count = 42n; export {alias} from './b.js';";
    let files = [("main.js", main), files[0], files[1], files[2], files[3]];
    let bundle = compile_javascript_modules("main.js", &files, &options).unwrap();
    for name in ["same", "count", "ok", "alias"] {
        assert_eq!(bundle.code.matches(&format!("def «{name}»")).count(), 1);
    }
    assert!(bundle.code.contains("(.bigint 42)"));
}

#[test]
fn missing_and_ambiguous_star_names_fail_only_when_requested() {
    for (request, message) in [
        ("import {x} from './facade.js';", "Ambiguous"),
        ("export {x as y} from './facade.js';", "Ambiguous"),
        ("import ignored from './facade.js';", "Missing"),
        ("export {default as y} from './facade.js';", "Missing"),
    ] {
        let source = format!("{request} export const answer = 42n;");
        let files = [
            ("main.js", source.as_str()),
            (
                "facade.js",
                "export * from './a.js'; export * from './shared.js';",
            ),
            (
                "shared.js",
                "export * from './a.js'; export * from './b.js';",
            ),
            ("a.js", "export const x = 1n; export default 1n;"),
            ("b.js", "export const x = 2n;"),
        ];
        let errors =
            compile_javascript_modules("main.js", &files, &Default::default()).unwrap_err();
        assert_eq!(errors[0].code, "JS_LINK");
        assert_eq!(errors[0].file_name, "main.js");
        assert!(errors[0].message.contains(message), "{errors:?}");
        assert!(errors[0].message.contains("facade.js"));
    }
}

#[test]
fn an_ambiguous_child_cannot_be_ignored_in_favor_of_another_star() {
    let files = [
        (
            "main.js",
            "export * from './a.js'; export * from './shared.js';",
        ),
        (
            "shared.js",
            "export * from './a.js'; export * from './b.js';",
        ),
        ("a.js", "export const x = 1n;"),
        ("b.js", "export const x = 2n;"),
    ];
    let bundle = compile_javascript_modules("main.js", &files, &Default::default()).unwrap();
    assert!(!bundle.code.contains("def «x»"));
    assert_eq!(bundle.modules.len(), 4);
    assert_eq!(bundle.requests.len(), 4);
}

#[test]
fn cycles_terminate_without_hiding_noncyclic_paths() {
    let files = [
        (
            "main.js",
            "export * from './a.js'; import {twice} from './b.js'; export const run = n => twice(n);",
        ),
        ("a.js", "export * from './b.js'; export * from './leaf.js';"),
        ("b.js", "export * from './a.js'; export * from './b.js';"),
        ("leaf.js", "export const twice = n => n * 2n;"),
    ];
    let bundle = compile_javascript_modules("main.js", &files, &Default::default()).unwrap();
    assert!(bundle.code.contains("def «twice»"));
    assert!(bundle.code.contains("def «run»"));
    assert!(bundle.code.contains(".call "));
    assert_eq!(bundle.requests.len(), 6);
    // Returning to a module under a different name can reach a real binding.
    let renamed = [
        ("a.js", "export * from './b.js'; export const x = 7n;"),
        ("b.js", "export {x as y} from './a.js';"),
    ];
    let bundle = compile_javascript_modules("a.js", &renamed, &Default::default()).unwrap();
    assert!(bundle.code.contains("def «y»"));
    assert_eq!(bundle.code.matches("(.bigint 7)").count(), 2);

    // An explicit re-export cycle blocks the identically named star binding.
    let cyclic = [
        (
            "a.js",
            "export {x} from './b.js'; export * from './leaf.js';",
        ),
        ("b.js", "export {x} from './a.js';"),
        ("leaf.js", "export const x = 7n;"),
    ];
    let errors = compile_javascript_modules("a.js", &cyclic, &Default::default()).unwrap_err();
    assert_eq!(errors[0].code, "JS_LINK");

    let empty = [
        ("a.js", "function local() {} export * from './b.js';"),
        ("b.js", "export default 1n; export * from './a.js';"),
    ];
    let bundle = compile_javascript_modules("a.js", &empty, &Default::default()).unwrap();
    assert!(!bundle.code.contains("def «"));
    assert!(!bundle.code.contains("Internal verification"));
}

#[test]
fn hidden_star_dependencies_are_still_checked() {
    for (dependency, code) in [
        ("export {none} from './main.js';", "JS_LINK"),
        ("export const hidden = () => freeName;", "JS_FREE"),
        ("export default function (", "JS_SYNTAX"),
        ("throw 1;", "JS_UNSUPPORTED"),
        ("export * from './absent.js';", "JS_LINK"),
    ] {
        let files = [
            (
                "main.js",
                "export * from './dep.js'; export const hidden = 1n;",
            ),
            ("dep.js", dependency),
        ];
        let errors =
            compile_javascript_modules("main.js", &files, &Default::default()).unwrap_err();
        assert_eq!(errors[0].code, code);
        assert_eq!(errors[0].file_name, "dep.js");
        assert!(errors[0].message.contains("main.js -> dep.js"));
    }
    let err =
        leaner::compile_javascript("export * from './dep.js';", &Default::default()).unwrap_err();
    assert_eq!(err[0].code, "JS_UNSUPPORTED");
}
