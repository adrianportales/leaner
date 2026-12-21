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
            "function a(x) { return x; } export const f = a => a(3);",
            "JS_UNSUPPORTED",
        ),
        ("export const f = () => new Number(1);", "JS_UNSUPPORTED"),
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

#[test]
fn certificates_require_exact_bytes_and_reproduce_worked_proofs() {
    use leaner::javascript_certificate;
    for (stem, name) in [
        ("sum", "Summation"),
        ("divideBy", "ChainedDivision"),
        ("coalesce", "Coalesce"),
        ("defaultIfNull", "DefaultIfNull"),
        ("guarded", "Guarded"),
        ("access", "Access"),
        ("revenue", "Revenue"),
        ("same", "Same"),
        ("safeInteger", "SafeInteger"),
        ("safeDivide", "SafeDivide"),
        ("product", "Product"),
        ("invoice", "Invoice"),
        ("add", "Addition"),
        ("difference", "Difference"),
        ("triangle", "Triangle"),
        ("iterative", "Iterative"),
        ("strict", "Strict"),
        ("grant", "Grant"),
        ("formula", "FormulaExample"),
        ("negate", "Negate"),
        ("price", "Pricing"),
        ("safe", "Safe"),
        ("affordable", "Budget"),
    ] {
        let options = CompileOptions {
            namespace: name.into(),
            ..Default::default()
        };
        let source = fs::read_to_string(format!("examples/javascript/{stem}.js")).unwrap();
        let expected = fs::read_to_string(format!("examples/javascript/{name}.lean")).unwrap();
        assert_eq!(javascript_certificate(&source, &options).unwrap(), expected);
        for changed in [
            source.replace("export ", "export /* outside */ "),
            source.replace("return ", "return\n"),
            format!("{source};"),
        ] {
            let error = javascript_certificate(&changed, &options).unwrap_err();
            assert_eq!(error[0].code, "JS_CERTIFICATE");
        }
    }
    for token in ["+", "-", "*", "/", "%"] {
        let source = format!("export function compute(a, b) {{\n    return a {token} b;\n}}\n");
        let code = javascript_certificate(&source, &CompileOptions::default()).unwrap();
        assert!(code.contains("Certified.BigIntCorrect"));
    }
    let temp = tempfile::tempdir().unwrap();
    let input = temp.path().join("outside.js");
    let output = temp.path().join("previous.lean");
    fs::write(&input, "export const f = x => !x;").unwrap();
    fs::write(&output, "previous").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .arg("--certify")
        .arg(input)
        .arg("-o")
        .arg(&output)
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains("JS_CERTIFICATE"));
    assert_eq!(fs::read_to_string(output).unwrap(), "previous");
}

#[test]
fn generated_programs_used_by_local_machine_proofs_are_current() {
    for (stem, namespace) in [("factorial", "Factorial"), ("positive", "Positive")] {
        let options = CompileOptions {
            namespace: namespace.into(),
            ..Default::default()
        };
        let source = fs::read_to_string(format!("examples/javascript/{stem}.js")).unwrap();
        let expected = fs::read_to_string(format!("examples/javascript/{namespace}.lean")).unwrap();
        assert_eq!(compile_javascript(&source, &options).unwrap(), expected);
    }
}

#[test]
fn infix_witness_preserves_source_precedence_and_encoded_entry() {
    let options = CompileOptions::default();
    let src = " export function $charge(a,b) {\r\n\treturn a - b * 2n - (a % 3n); }\n";
    let result = leaner::javascript_certificate(src, &options).unwrap();
    assert!(result.contains("Infix.Correct"));
    assert!(result.contains("(.binary .sub (.binary .sub .first (.binary .mul .second (.lit 2))) (.binary .rem .first (.lit 3)))"));
    assert!(result.contains("«ts_u24_63_68_61_72_67_65»"));
    for invalid in [
        src.replace("return ", "return\n"),
        src.replace("2n", "0x2n"),
        src.replace("2n", "2.5"),
        src.replace("3n", "3_0n"),
        src.replace("; }", " }"),
        src.replace("return ", "return /* noop */ "),
    ] {
        assert!(leaner::javascript_certificate(&invalid, &options).is_err());
    }
}

#[test]
fn rest_arrays_and_strict_arguments_cannot_escape_into_scalar_bindings() {
    for source in [
        "export function f(...xs){return xs;}",
        "export function f(...xs){var xs=42;return xs.length;}",
        "export function f(){return arguments;}",
        "export function f(){return arguments.join();}",
        "export function f(){return arguments.callee;}",
        "export function f(){arguments[0]=7;return arguments[0];}",
        "export const f = (...xs) => arguments.length;",
    ] {
        let error = compile_javascript(source, &CompileOptions::default()).unwrap_err();
        assert!(
            matches!(error[0].code.as_str(), "JS_UNSUPPORTED" | "JS_FREE"),
            "{source}"
        );
    }
}

#[test]
fn unsupported_object_semantics_never_collapse_to_primitive_bindings() {
    for body in [
        "const a = [1]; return a;",
        "const a = [1]; let b = a; b[0] = 2; return a[0];",
        "const a = [1]; a[1] = 2;",
        "let a = [1]; a = [];",
        "const a = [,2]; return a.length;",
        "const a = [1]; return a[x];",
        "const a = [1]; let i = 0; i = 'map'; return a[i];",
        "const a = [1]; let i = 0; i += x; return a[i];",
        "const a = [1]; let i = 0; for (i of ['map']) return a[i];",
        "const a = [1]; let i = 0; { const i = 'map'; return a[i]; }",
        "const a = [1]; a.length = 0;",
        "const a = [1]; return a.map;",
        "const a = [1]; return a.map(async v => v).length;",
        "const a = [1]; return a.map(v => { var x = v; return x; }).length;",
        "const a = [1]; return a.map(function(v){return arguments[0];}).length;",
        "const a = [1,2]; return a.map(v=>a.pop()).length;",
        "const a = [1]; return a.filter(v=>v);",
        "const a = [1]; return a.map(v=>()=>v).length;",
        "const a = [{x}]; return a[0].x;",
        "const a = { get x() { return 1; } }; return a.x;",
        "const a = { [x]: 1 }; return a.x;",
        "const a = {__proto__: x}; return a.x;",
        "const a = { ...x }; return a.x;",
        "const a = { x }; return a.toString;",
        "const a = { x }; return a === a;",
        "const a = {join: x}; return a.join();",
        "const a = [1]; return JSON.stringify(a, null, 2);",
        "const a = [1]; const JSON = 1; return JSON.stringify(a);",
        "return JSON.stringify({toJSON(){return 0;}});",
        "return JSON.stringify({a:{b:1}});",
        "const Array = 3; return Array.isArray([]);",
        "const Object = {}; return Object.hasOwn({},x);",
        "const a = new Uint8Array(x); return a[0];",
        "const a = new Uint8Array(1025); return a[0];",
        "const a = new Uint8Array(1); const b = a; return b[0];",
        "const a = new Uint8Array([1]); return a.buffer;",
        "const a = new Uint8Array([1]); return a[x] = 1;",
        "const a = new Uint8Array([1]); const Uint8Array = 1; return a[0];",
        "const Int8Array = 4; return Int8Array.BYTES_PER_ELEMENT;",
        "const a = new BigUint64Array(1); return a.length = 1;",
        "const a = new Float32Array(1); return a.set([0]);",
        "for (const y of [ ...{x} ]) return y;",
        "const a = [1,2]; const b = a.reverse(); return b[0];",
        "const a = [1]; const b = a.concat({x}); return b.length;",
        "const a = x.split('.'); a[1] = 5; return a.length;",
        "const a = Object.keys(x); const Object = 1; return a.length;",
        "const a = Array.from(x); const Array = 1; return a.length;",
        "const a = new Uint8Array(2); a.sort(); return a[0];",
        "const a = x.split('.'); return a;",
        "const a = {x}; return [a].length;",
        "const a = [1]; let i = 0; for (i in {map: 1}) return a[i];",
    ] {
        let source = format!("export function f(x) {{ {body} }}");
        let errors = compile_javascript(&source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "JS_UNSUPPORTED", "{source}: {errors:?}");
    }
}

#[test]
fn predicate_certificates_classify_comparisons_and_lazy_alternatives() {
    let options = CompileOptions::default();
    for op in ["<", ">", "<=", ">=", "===", "!==", "==", "!="] {
        for (extra, tag) in [("", "compare"), (" ? a : a / b", "choose")] {
            let source = format!("export function f(a,b) {{ return (a {op} b * 2n){extra}; }}");
            let result = leaner::javascript_certificate(&source, &options).unwrap();
            assert!(result.contains("Predicate.Correct"));
            assert!(result.contains(&format!("(.{tag} ")));
        }
    }
    for expr in [
        "a == b == 1n",
        "a && 1n",
        "a ? 1n : b",
        "a < b ? true : false",
        "a ?? (b || NaN)",
        "a ?? b ?? undefined",
        "a != null ? a : Infinity",
        "a && b ? a === b : b > 0",
    ] {
        let source = format!("export function f(a,b) {{ return {expr}; }}");
        let proof = leaner::javascript_certificate(&source, &options).unwrap();
        assert!(proof.contains("Conditional.Correct"), "{expr}");
    }
    for expr in [
        "a == b == -1n",
        "a && ++b",
        "a ? b() : 0",
        "a < b ? true : \"no\"",
    ] {
        let source = format!("export function f(a,b) {{ return {expr}; }}");
        let diagnostics = leaner::javascript_certificate(&source, &options).unwrap_err();
        assert_eq!(diagnostics[0].code, "JS_CERTIFICATE");
    }
}

#[test]
fn keyed_collections_cannot_expose_stale_snapshots_or_storage() {
    for body in [
        "const s = new Set([1]); return s;",
        "const m = new Map(); return m.set(1,2);",
        "const m = new Map(); const a = m.keys(); m.set(1,2); return [...a][0];",
        "const s = new Set([1]); for (const v of s) s.add(v+1);",
        "const m = new Map(); for (const v of m.keys()) m.clear();",
        "const a = new Set([{}]); return a.size;",
        "let Set; const a = new Set(); return a.size;",
        "const a = new Map(); return a.get;",
        "const a = new Set(); a.size = 1;",
    ] {
        let src = format!("export function f(){{{body}}}");
        assert!(
            compile_javascript(&src, &CompileOptions::default()).is_err(),
            "{body}"
        );
    }
}

#[test]
fn dates_require_a_deterministic_constructor_and_an_unshadowed_intrinsic() {
    for body in [
        "return Date.now();",
        "return Date(0);",
        "return new Date().getTime();",
        "return new Date(...x).getTime();",
        "const d = new Date(0); return d.toLocaleString();",
        "const d = new Date(0); let Date; return d.getTime();",
        "const Date = 3; return Date.UTC(2000,0,1);",
    ] {
        let source = format!("export function f(x){{{body}}}");
        assert!(
            compile_javascript(&source, &CompileOptions::default()).is_err(),
            "{body}"
        );
    }
}

#[test]
fn unsupported_regular_expressions_are_rejected_before_emitting_lean() {
    for body in [
        r"return /\p{Letter}/u.test(x);",
        r"return /[\q{abc}]/v.test(x);",
        "return /(?<=a)b/y.test(x);",
        "return /a(?=b)/.test(x);",
        r"return /(a)\1/.test(x);",
        "return /a{513}/.test(x);",
        "const r=/a/g; return r.test(x) && r.test(x);",
        "return /a/.exec(x);",
        "return new RegExp(x).test('hello');",
    ] {
        let src = format!("export function f(x){{{body}}}");
        let err = compile_javascript(&src, &CompileOptions::default()).unwrap_err();
        assert_eq!(err[0].code, "JS_UNSUPPORTED", "{body}");
    }
}

#[test]
fn direct_call_certificates_separate_the_helper_from_its_caller() {
    let opts = CompileOptions::default();
    let helper = "function mix(x,y){return y-x;}";
    let caller = "export function f(a,b){return ((mix)(b,a/2n));}";
    for src in [format!("{helper}{caller}"), format!("{caller}\r\n{helper}")] {
        let proof = leaner::javascript_certificate(&src, &opts).unwrap();
        assert!(proof.contains("Compose.Correct"));
        assert!(proof.contains("\"f\" \"a\" \"b\" \"mix\" \"x\" \"y\""));
        assert!(
            proof.contains("(.binary .sub .second .first) .second (.binary .div .first (.lit 2))")
        );
    }
    for changed in [
        "export function f(mix,b){return mix(b,b);}",
        "export function f(a,b){return f(a,b);}",
        "export function f(a,b){return mix(b);}",
        "export function f(a,b){return mix(b,a,);}",
        "export function f(a,b){return mix(b,a,2n);}",
        "export function f(a,b){return mix?.(b,a);}",
        "export function f(a,b){return mix(b,x);}",
        "export function f(a,b){return mix(a,b)+1n;}",
        "export function f(a,b){return mix(a,b)}",
        "export function f(a,b){return mix(a,b);} function other(){}",
    ] {
        let src = format!("{helper}{changed}");
        let err = leaner::javascript_certificate(&src, &opts).unwrap_err();
        assert_eq!(err[0].code, "JS_CERTIFICATE");
    }
}

#[test]
fn branch_checks_distinguish_early_returns_and_else_scopes() {
    let options = CompileOptions::default();
    for (body, style) in [
        ("if(x<y)return x;return y;", "early"),
        ("if(x<y){return x;}return y;", "early"),
        ("if(x<y)return x;else return y;", "ifElse"),
        ("if(x<y){return x;}else{return y;}", "ifElse"),
    ] {
        let source = format!("export function min(x,y){{{body}}}");
        let proof = leaner::javascript_certificate(&source, &options).unwrap();
        assert!(proof.contains("Branch.Correct"));
        assert!(proof.contains(&format!(
            ".{style} (.choose .lt .first .second .first .second)"
        )));
    }
    for body in [
        "if(x<y)return x;return y",
        "if(x<y)return x;",
        "if(x<y)return x;{return y;}",
        "if(x<y){return\nx;}return y;",
        "if(x<y){return x;}else{return 2;}",
        "if(x<y){return x;}else{return z;}",
        "if(x<y){return x;}else{return 0x10n;}",
        "if(x<y){return x;}else{return x?x:y;}",
        "if(x<y){return x;}else{return y;}return 0n;",
    ] {
        let src = format!("export function min(x,y){{{body}}}");
        assert_eq!(
            leaner::javascript_certificate(&src, &options).unwrap_err()[0].code,
            "JS_CERTIFICATE"
        );
    }
}

#[test]
fn unary_queries_bind_their_argument_and_require_unshadowed_intrinsics() {
    let opts = CompileOptions::default();
    for (expr, operation) in [
        ("Number.isNaN(x)", "isNaN"),
        ("Number. isFinite ( x )", "isFinite"),
        ("Number.isInteger((x))", "isInteger"),
        ("(Number.isSafeInteger(x))", "isSafeInteger"),
        ("typeof (x)", "typeOf"),
        ("void x", "voidOp"),
        ("Boolean(x)", "boolean"),
        ("!x", "neg"),
        ("!(!x)", "doubleNeg"),
    ] {
        let src = format!("export function query(x) {{ return {expr}; }}");
        let proof = leaner::javascript_certificate(&src, &opts).unwrap();
        assert!(proof.contains("Unary.Correct"));
        assert!(proof.contains(&format!("\"query\" \"x\" .{operation} «query»")));
    }
    for src in [
        "export function Number(x){return Number.isNaN(x);}",
        "export function f(Boolean){return Boolean(Boolean);}",
        "export function f(x){return Boolean(y);}",
        "export function f(x){return Number.isFinite(x,x);}",
        "export function f(x){return Number.isFinite(x,);}",
        "export function f(x){return (Boolean)(x);}",
        "export function f(x){return void (x++);}",
        "export function f(x){return typeof unknown;}",
    ] {
        assert_eq!(
            leaner::javascript_certificate(src, &opts).unwrap_err()[0].code,
            "JS_CERTIFICATE"
        );
    }
}

#[test]
fn boolean_certificates_preserve_arity_short_circuiting_and_precedence() {
    let options = CompileOptions::default();
    for (args, body, term) in [
        (
            "flag",
            "!(!flag || false)",
            "(.one \"flag\") (.neg (.disj (.neg .first) (.lit false)))",
        ),
        (
            "x, xx",
            "x || xx && !false",
            "(.disj .first (.conj .second (.neg (.lit false))))",
        ),
        (
            "a, b",
            "(a || b) && true",
            "(.conj (.disj .first .second) (.lit true))",
        ),
    ] {
        let src = format!("export function enabled({args}) {{ return {body}; }}");
        let code = leaner::javascript_certificate(&src, &options).unwrap();
        assert!(code.contains("BooleanExpr.Correct"));
        assert!(code.contains(term));
    }
    for (body, op) in [
        ("x ?? y", "coalesce"),
        ("x || 0", "orElse"),
        ("x && y", "andThen"),
    ] {
        let src = format!("export function f(x,y){{return {body};}}");
        let code = leaner::javascript_certificate(&src, &options).unwrap();
        assert!(code.contains(&format!("(.binary .{op} .first")));
    }
    let proof = leaner::javascript_certificate(
        "export function f(undefined,NaN){return undefined ?? NaN;}",
        &options,
    )
    .unwrap();
    assert!(proof.contains("(.binary .coalesce .first .second)"));
    for body in ["x & y", "x ?? y++", "x && -y", "x || 0x3", "x || unknown"] {
        let src = format!("export function enabled(x,y) {{ return {body}; }}");
        let err = leaner::javascript_certificate(&src, &options).unwrap_err();
        assert_eq!(err[0].code, "JS_CERTIFICATE");
    }
}

#[cfg(unix)]
#[test]
fn a_noop_lean_command_cannot_publish_a_certificate() {
    let temp = tempfile::tempdir().unwrap();
    let output = temp.path().join("Previous.lean");
    fs::write(&output, "previous").unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_leaner"))
        .args(["--certify", "--json", "examples/javascript/price.js", "-o"])
        .arg(&output)
        .env("LEAN", "true")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8_lossy(&result.stderr).contains("CLI_LEAN"));
    assert_eq!(fs::read_to_string(output).unwrap(), "previous");
}

#[test]
fn certificate_binders_keep_names_separate_from_literal_suffixes() {
    let opts = CompileOptions::default();
    for (params, body, expected) in [
        ("n, n1", "n1 + n * 2n", "Named.Correct"),
        ("b, a", "a - b", "Named.Correct"),
        ("left, right", "left < right", "Named.PredicateCorrect"),
        (
            "x, $fee",
            "x >= $fee ? x - $fee : 0n",
            "Named.PredicateCorrect",
        ),
    ] {
        let src = format!("export function bill({params}) {{ return {body}; }}");
        let result = leaner::javascript_certificate(&src, &opts).unwrap();
        assert!(result.contains(expected));
    }
    for body in ["x + a", "x + 0x10n", "y - 1_000n", "x - 2.5", "z + y"] {
        let src = format!("export function bill(x,y) {{ return {body}; }}");
        let error = leaner::javascript_certificate(&src, &opts).unwrap_err();
        assert_eq!(error[0].code, "JS_CERTIFICATE");
    }
}

#[test]
fn rest_fold_checks_the_iterable_item_and_accumulator() {
    let opts = CompileOptions::default();
    let body = "export function f(...xs){let a=12n;for(const x of xs){a+=x;}return a;}";
    for (token, op) in [
        ("+", "add"),
        ("-", "sub"),
        ("*", "mul"),
        ("/", "div"),
        ("%", "rem"),
    ] {
        for update in [format!("a{token}=x"), format!("a=(a{token}(x))")] {
            let src = body.replace("a+=x", &update);
            let code = leaner::javascript_certificate(&src, &opts).unwrap();
            assert!(code.contains("Fold.Correct"));
            assert!(code.contains(&format!("\"f\" \"xs\" \"a\" \"x\" 12 .{op}")));
        }
    }
    for (from, to) in [
        ("...xs", "xs"),
        ("...xs", "n,...xs"),
        ("of xs", "of arguments"),
        ("const x", "let x"),
        ("a+=x", "a-=a"),
        ("a+=x", "a=x+a"),
        ("a+=x", "a=x"),
        ("x of xs", "xs of xs"),
        ("12n", "12"),
        ("12n", "0xcn"),
        ("{a+=x;}", "a+=x;"),
        ("return a;", "return a"),
        ("return a;", "return 3n;"),
    ] {
        let src = body.replace(from, to);
        let err = leaner::javascript_certificate(&src, &opts).unwrap_err();
        assert_eq!(err[0].code, "JS_CERTIFICATE", "{src}");
    }
}

#[test]
fn while_certificate_requires_a_counter_decreasing_by_one_after_the_update() {
    let opts = CompileOptions::default();
    let template = "export function f(n){let total=0n;while(n>0n){total+=n;n--;}return total;}";
    for (dec, variant) in [
        ("n--", "postfix"),
        ("--n", "predec"),
        ("n-=1n", "subtract"),
        ("n=n-1n", "subtract"),
    ] {
        for op in ["+", "-", "*", "/", "%"] {
            for expr in [format!("total{op}=n"), format!("total=(total{op}n)")] {
                let src = template.replace("n--", dec).replace("total+=n", &expr);
                let code = leaner::javascript_certificate(&src, &opts).unwrap();
                assert!(code.contains("While.Correct") && code.contains(variant));
            }
        }
    }
    for (old, new) in [
        ("0n;", "0;"),
        ("let", "var"),
        ("n>0n", "n>=0n"),
        ("n>0n", "n>1n"),
        ("total+=n", "total+=1n"),
        ("total+=n", "total=n+total"),
        ("n--", "n++"),
        ("n--", "n-=2n"),
        ("n--", "total--"),
        ("n--", "n=n/n"),
        ("total+=n;n--", "n--;total+=n"),
        ("n--;", "n--"),
        ("return total", "return n"),
    ] {
        let src = template.replace(old, new);
        assert_eq!(
            leaner::javascript_certificate(&src, &opts).unwrap_err()[0].code,
            "JS_CERTIFICATE",
            "{src}"
        );
    }
}

#[test]
fn arithmetic_certificates_distinguish_decimal_numbers_bigints_and_encoded_bits() {
    let options = CompileOptions::default();
    for (args, body, expected) in [
        ("x", "x - x", "none (.binary .sub .first .first)"),
        ("x,y", "x+9007199254740993", "(.number 0x4340000000000000)"),
        ("x,y", "x/0n + (y-1)", "(.binary .div .first (.bigint 0))"),
        ("x,y", "x + y", "theorem f_arithmetic_correct"),
        ("x", "42n", "none (.bigint 42)"),
    ] {
        let src = format!("export function f({args}){{return {body};}}");
        let code = leaner::javascript_certificate(&src, &options).unwrap();
        assert!(
            code.contains("Arithmetic.Correct") && code.contains(expected),
            "{code}"
        );
    }
    for body in [
        "0x10", "0b11", "0o7", "1_000", "2e5", "1.", "-1", "+x", "y/2",
    ] {
        let src = format!("export function f(x){{return {body};}}");
        let err = leaner::javascript_certificate(&src, &options).unwrap_err();
        assert_eq!(err[0].code, "JS_CERTIFICATE", "{body}");
    }
}

#[test]
fn only_initialized_immutable_module_values_can_be_inlined() {
    for source in [
        "export default f; const f = () => 1;",
        "export default n; const n = 3n;",
        "const n = 3n; export function f() { return ++n; }",
        "const Math = 3n; export function f() { return Math.floor(2); }",
        "let n = 1; export function f() { return n; }",
        "const n = sideEffect(); export function f() { return n; }",
    ] {
        let errors = compile_javascript(source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "JS_UNSUPPORTED", "{source}: {errors:?}");
    }
    for source in [
        "export const c = 42;",
        "function twice(x) { return x + x; }",
        "export function add(a, b) { return a + b; } export const other = true;",
    ] {
        assert_eq!(
            leaner::javascript_certificate(source, &CompileOptions::default()).unwrap_err()[0].code,
            "JS_CERTIFICATE",
        );
    }
}

#[test]
fn repetition_and_padding_require_a_bounded_literal_count() {
    for method in ["repeat", "padStart", "padEnd"] {
        for count in ["65537", "1e9", "x", "0.5"] {
            let src = format!("export const f = x => 'a'.{method}({count});");
            let errors = compile_javascript(&src, &CompileOptions::default()).unwrap_err();
            assert_eq!(errors[0].code, "JS_UNSUPPORTED");
        }
        compile(&format!("export const f = x => 'a'.{method}(65536);"));
    }
}

#[test]
fn lexical_certificates_preserve_abrupt_initializers_and_binding_identity() {
    let options = CompileOptions::default();
    for (code, term) in [
        ("const c=a/0n; return b;", ".binary .div .first (.lit 0)"),
        (
            "const c=b; return c+c*a;",
            ".binary .add .bound (.binary .mul .bound .first)",
        ),
    ] {
        let src = format!("export function charge(a,b) {{ {code} }}");
        let proof = leaner::javascript_certificate(&src, &options).unwrap();
        assert!(proof.contains("Binding.Correct"));
        assert!(proof.contains(term));
    }
    for code in [
        "let c=a; return c;",
        "const c=c; return b;",
        "const c=a, d=b; return d;",
        "const c=0x10n; return b;",
        "const c=1n\n return c;",
        "const c=a; return c > b;",
        "const c=a; return b + 1;",
    ] {
        let src = format!("export function charge(a,b) {{ {code} }}");
        let error = leaner::javascript_certificate(&src, &options).unwrap_err();
        assert_eq!(error[0].code, "JS_CERTIFICATE");
    }
}

#[test]
fn binding_patterns_reject_rest_nested_heaps_and_inherited_values() {
    for body in [
        "const [a, ...b] = [x];",
        "const {a, ...b} = {a:x};",
        "const [[a]] = [[x]];",
        "const {a:{b}} = {a:{b:x}};",
        "const {toString} = {};",
        "const {__proto__} = {};",
        "const {constructor: c} = {};",
        "const {[x]: a} = {};",
    ] {
        let source = format!("export function f(x) {{ {body} }}");
        let errors = compile_javascript(&source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "JS_UNSUPPORTED", "{source} {errors:?}");
    }
}

#[test]
fn primitive_equality_checks_both_parameters_and_the_intrinsic_binding() {
    let options = CompileOptions::default();
    for (body, op) in [
        ("((left)) === (right)", "strictEq"),
        ("left !== right", "strictNe"),
        ("Object . is((left), right)", "sameValue"),
    ] {
        let src = format!("export function compare(left,right) {{ return {body}; }}");
        let proof = leaner::javascript_certificate(&src, &options).unwrap();
        assert!(proof.contains("Equality.Correct"));
        assert!(proof.contains(&format!(" \"right\" .{op}")));
    }
    for src in [
        "export function Object(a,b){return Object.is(a,b);}",
        "export function f(a,Object){return Object.is(a,Object);}",
        "export function f(a,b){return Object.is(a,a);}",
        "export function f(a,b){return Object.is(b,a);}",
        "export function f(a,b){return Object.is(a,b,);}",
        "export function f(a,b){return (Object.is)(a,b);}",
        "export function f(a,b){return Object.is(a,b,1n / 0n);}",
    ] {
        let error = leaner::javascript_certificate(src, &options).unwrap_err();
        assert_eq!(error[0].code, "JS_CERTIFICATE");
    }
}
