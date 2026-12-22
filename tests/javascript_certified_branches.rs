use leaner::{CompileOptions, compile_javascript_heap, javascript_heap_certificate};

#[test]
fn branch_proposal_uses_the_unmodified_heap_module_and_wrapper() {
    let opts = CompileOptions {
        namespace: "BranchCandidate".into(),
        ..Default::default()
    };
    for (body, proof, instructions) in [
        (
            "const delta=x-y; return delta<0n ? -delta : delta",
            "uniform",
            &[".binary .lt", ".branch .falsy", ".jump ", ".unary .minus"][..],
        ),
        (
            "if(x===y)throw x; if(!x || y>x){const r=x+y; return r} return +x",
            "mixed",
            &[
                ".binary .strictEq",
                ".branch .truthy",
                ".enter",
                ".raise",
                ".unary .plus",
            ][..],
        ),
        (
            "return x<=y && y!==0n",
            "uniform",
            &[".binary .le", ".binary .strictEq", ".logicalNot", ".dup 0"][..],
        ),
    ] {
        let source = format!("/* source */ export function choose(x,y){{{body}}}\r\n");
        let plain = compile_javascript_heap(&source, &opts).unwrap();
        let candidate = javascript_heap_certificate(&source, &opts).unwrap();
        let target = plain
            .split_once("\n\n")
            .unwrap()
            .1
            .rsplit_once("\nend ")
            .unwrap()
            .0;
        assert!(candidate.contains(target));
        for op in instructions {
            assert!(target.contains(op), "{body} omitted {op}");
        }
        assert!(candidate.contains("Certified.Control.Correct"));
        assert!(candidate.contains("ts_program «choose»"));
        assert!(candidate.contains("theorem choose_result (ts_v0 ts_v1 : Int)"));
        assert!(candidate.contains(&format!("choose_correct.{proof}")));
    }
}

#[test]
fn unsupported_but_compilable_branches_do_not_get_a_certificate() {
    for body in [
        "if(x)return y",
        "if(x)return 1; return 0n",
        "if(x){let x=2n;return x}return y",
        "if(x)return missing;else return x",
        "if(x)return y;else y=0n;return y",
        "if(x)throw y; return x / y",
        "return x<y ? 0n : (x<y) + 1n",
        "return x ? y : x ?? y",
    ] {
        let source = format!("export function choose(x,y){{{body}}}");
        compile_javascript_heap(&source, &CompileOptions::default()).unwrap();
        let errors = javascript_heap_certificate(&source, &CompileOptions::default()).unwrap_err();
        assert_eq!(errors[0].code, "JS_CERTIFICATE", "{body}");
    }
}
