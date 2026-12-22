mod project_support;

use leaner::project::{EmitMode, TranslationTarget};
use project_support::{capture_pair, compiler};
use serde_json::Value;
use sha2::{Digest, Sha256};

#[test]
fn certificate_uses_the_exact_import_free_emit_and_linked_declaration() {
    let driver = compiler();
    let snapshot = capture_pair(
        driver.tools().clone(),
        "import type { Flag } from './dep.js'; export function negate(x: Flag) { return !x; }",
        "export type Flag = boolean;",
    );
    let options = leaner::CompileOptions {
        namespace: "Example".into(),
        ..Default::default()
    };
    let producer = "a".repeat(64);
    let mode = EmitMode::Standard;
    let manifest = driver
        .manifest_artifact(
            &snapshot,
            mode,
            &options,
            TranslationTarget::JavaScript,
            &producer,
        )
        .unwrap();
    let proposed = driver
        .certificate_candidate(&snapshot, mode, &options, &producer)
        .unwrap();
    let data: Value = serde_json::from_slice(manifest.bytes()).unwrap();
    assert_eq!(manifest.bytes(), proposed.translation.bytes());
    assert_eq!(data["payload"]["evidence"]["certification"], "notRequested");
    let linked = data["payload"]["lean"]["code"].as_str().unwrap();
    assert_eq!(manifest.lean(), linked);
    assert!(proposed.code.contains(linked));
    assert_eq!(proposed.export, "negate");
    assert_eq!(proposed.theorem, "Example.negate_project_correct");
    let emitted = b"export function negate(x) { return !x; }\n//# sourceMappingURL=main.js.map";
    assert_eq!(proposed.module.path, "dist/main.js");
    assert_eq!(
        proposed.module.sha256,
        format!("{:x}", Sha256::digest(emitted))
    );
    let bytes = proposed
        .code
        .split_once("MappedUnary.Correct\n      [")
        .unwrap()
        .1
        .split_once(']')
        .unwrap()
        .0
        .split(',')
        .map(|n| n.trim().parse::<u8>().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(bytes, emitted);
    assert!(
        proposed
            .code
            .contains(r#"] "negate" "main" "x" .neg «negate»"#)
    );
    let imports = leaner::runtime_dependencies(&proposed.code).unwrap();
    assert!(
        imports
            .iter()
            .any(|(module, _)| *module == "Source/Local/MappedUnary")
    );
    // A change to the numerical policy invalidates the request even for
    // a definition whose two Boolean outcomes would be unchanged.
    let changed = leaner::CompileOptions {
        numbers: leaner::NumberMode::Int,
        ..options
    };
    let errors = driver
        .certificate_candidate(&snapshot, mode, &changed, &producer)
        .err()
        .expect("the local JS machine requires binary64");
    assert_eq!(errors[0].code, "JS_NUMBERS");
}

#[test]
fn reject_imported_graphs_and_extra_code_even_when_lowering_succeeds() {
    let driver = compiler();
    for (source, expected) in [
        (
            "import { f } from './dep.js'; export function g(x: boolean) { return f(x); }",
            "import-free",
        ),
        (
            "import type { Flag } from './dep.js'; export function g(x: Flag) { return x; }",
            "unary",
        ),
        (
            "import type { Flag } from './dep.js'; export function g(x: Flag) { return !x; } export function h(x: Flag) { return !x; }",
            "unary",
        ),
    ] {
        let snapshot = capture_pair(
            driver.tools().clone(),
            source,
            "export type Flag = boolean; export function f(x: Flag) { return !x; }",
        );
        let errors = driver
            .certificate_candidate(
                &snapshot,
                EmitMode::Standard,
                &Default::default(),
                &"b".repeat(64),
            )
            .err()
            .expect("outside the project proof grammar");
        assert_eq!(errors[0].code, "JS_CERTIFICATE");
        assert!(errors[0].message.contains(expected), "{errors:?}");
    }
}
