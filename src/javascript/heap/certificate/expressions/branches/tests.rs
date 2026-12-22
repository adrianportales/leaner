use super::super::propose;
use super::{CERT, HEAP, MAX_NESTING, MAX_PATHS};

fn certificate(body: &str) -> Option<String> {
    propose(&format!("export function classify(x,y,z){{{body}}}"))
}

#[test]
fn branch_bytes_include_comments_and_the_checked_body_span() {
    let source = " /*head*/ export /*a*/ function classify(x,y,) {\r\n\
      const less=x<y // end\r\n\
      if(less) { const z=y-x; throw z }\n\
      return x-y } /*tail*/ ;";
    let proof = propose(source).unwrap();
    let (header, tree) = proof.split_once("] ⟨").unwrap();
    let bytes = header.split_once('[').unwrap().1;
    assert!(
        bytes
            .split(',')
            .map(|n| n.trim().parse::<u8>().unwrap())
            .eq(source.bytes())
    );
    let start = source.find("function").unwrap();
    let len = source.rfind('}').unwrap() + 1 - start;
    assert!(tree.contains(&format!(", {start}, {len}⟩ ts_program «classify»")));
    assert!(tree.contains("(.block (.localVar \"z\" false"));
    assert!(tree.contains(&format!("{CERT}.Control.certify")));
    assert!(tree.contains("classify_correct.mixed"));
    assert!(tree.contains(&format!("{HEAP}.Throws")));
    assert!(tree.contains(&format!("{HEAP}.Returns")));
}

#[test]
fn comparisons_are_bigint_relations_and_preserve_operator_identity() {
    for (token, tag, relation) in [
        ("<", "lt", "<"),
        ("<=", "le", "≤"),
        (">", "gt", ">"),
        (">=", "ge", "≥"),
        ("==", "eq", "="),
        ("===", "strictEq", "="),
        ("!=", "ne", "≠"),
        ("!==", "strictNe", "≠"),
    ] {
        let proof = certificate(&format!("return x+y*z {token} -z")).unwrap();
        assert!(proof.contains(&format!("(.binary (.compare .{tag})")));
        assert!(proof.contains(&format!(
            "(decide (((ts_v0 + (ts_v1 * ts_v2)) : Int) {relation} (-ts_v2)))"
        )));
        assert!(proof.contains(".Branches.Scalar.boolean"));
    }
}

#[test]
fn expressions_select_only_the_live_operand_or_local_initializer() {
    let proof = certificate("const a=x?y:z, b=a>0n?+a:-a; return b").unwrap();
    let goal = proof.split_once("theorem classify_result").unwrap().1;
    assert!(goal.contains("let ts_v3 : Int := ts_v1"));
    assert!(goal.contains("let ts_v3 : Int := ts_v2"));
    assert!(goal.contains("if (ts_v3 : Int) > 0 then"));
    assert!(goal.contains(".Arithmetic.ThrowsTypeError"));
    assert!(goal.contains("let ts_v4 : Int := (-ts_v3)"));
    assert!(goal.contains(&format!("{HEAP}.Returns")));
    let logic = certificate("return x || y && +z").unwrap();
    assert!(logic.contains("(.binary (.logical false) (.ref \"x\") (.binary (.logical true)"));
    assert!(logic.contains("(.leaf (.failed .typeError))"));
    let select = certificate("return x<y ? x : y<z ? y : z").unwrap();
    assert!(select.contains("classify_correct.uniform"));
    assert!(select.contains(".Branches.Scalar.integer"));
}

#[test]
fn arms_have_distinct_scopes_and_must_finish() {
    for body in [
        "if(x){const a=1n; return a}else {const a=2n;throw a}",
        "if (x) return x\nelse if (y<z) throw y; else return z",
        "if(x)if(y)return y;else throw x;return z",
        "if(x) {if(y) return x; const k=z-x; throw k} return y",
        "if(x) return y; const active=y>z; if(active)return true; throw false",
        "const a=x?true:y; if(a) return a; return !a",
        "if(x) return y/*\r*/else throw z",
    ] {
        assert!(certificate(body).is_some(), "{body}");
    }
    for body in [
        "if(x) return y",
        "if(x) return y; else { const n=1n }",
        "if(x) return y else throw z",
        "if(x) return\nx; else throw z",
        "if(x) throw/*\r*/z; return x",
        "if(x)const v=1n; return v",
        "if(x) {const v=1n;return v} return v",
        "if(x) return k; const k=3n; return k",
        "const k=0n; if(x){let k=1n;return k}return k",
        "if(x) return y; else return z; return x",
        "if(x) {x=y;return x}return y",
        "if(x)return 42;return y",
        "return x ? y : unknown",
        "return x ? y : (x ? true : false) * z",
        "return x<y<z",
        "return !(x<y) + z",
        "return x > = y",
        "return x !/*sep*/== y",
        "return x & & y",
        "return x ?? y",
        "return x ? y",
        "return x ? y,z : z",
    ] {
        assert!(certificate(body).is_none(), "{body}");
    }
}

#[test]
fn generated_names_do_not_resolve_to_the_export() {
    for body in ["return x", "if(x)return x;throw x", "return x<0n"] {
        let proof = propose(&format!("export function rfl(x){{{body}}}")).unwrap();
        assert_eq!(proof.matches("_root_.rfl").count(), 2);
    }
    let proof = propose("export function decide_eq_true_eq(x){return x<0n?-x:x}").unwrap();
    assert!(proof.contains("_root_.decide_eq_true_eq] using"));
    assert!(proof.contains("theorem decide_eq_true_eq_result"));
    let zero = propose("export function Int(){if(0n)throw false;return true}").unwrap();
    assert!(zero.contains("theorem ts_u49_6e_74_result :"));
    assert!(!zero.contains("ts_v0"));
}

#[test]
fn concise_results_still_prove_all_short_circuit_paths() {
    for (op, lemma) in [
        ("&&", "ite_else_decide_self"),
        ("||", "ite_then_decide_self"),
    ] {
        let proof = certificate(&format!("return x<y {op} y<z")).unwrap();
        let result = proof.split_once("theorem classify_result").unwrap().1;
        assert!(result.contains(&format!(" {op} ")));
        assert!(result.contains(&format!("_root_.{lemma}")));
    }
    let proof = certificate("if (x && y) return z; throw x").unwrap();
    let (statement, checked) = proof
        .split_once("theorem classify_result")
        .unwrap()
        .1
        .split_once(" := by")
        .unwrap();
    assert_eq!(statement.matches("if (ts_v0 : Int) ≠ 0").count(), 1);
    assert_eq!(
        checked
            .matches(".test (decide ((ts_v0 : Int) ≠ 0))")
            .count(),
        2
    );
    assert!(checked.contains("Control.retestNo"));
}

#[test]
fn costs_bound_expanded_paths_and_nesting() {
    let early = |n| certificate(&("if(x)return y;".repeat(n) + "return z"));
    assert!(early(MAX_PATHS - 1).is_some());
    assert!(early(MAX_PATHS).is_none());
    let sum = |n| certificate(&format!("return {}", vec!["(x?y:z)"; n].join("+")));
    assert!(sum(MAX_PATHS.ilog2() as usize).is_some());
    assert!(sum(MAX_PATHS.ilog2() as usize + 1).is_none());
    let chain = |n| certificate(&format!("return {}", vec!["x"; n].join("&&")));
    assert!(chain(5).is_some());
    assert!(chain(6).is_none());
    // Four two-way initializers visit 6*(1+2+4+8) nodes. Their suffix
    // visits another 16*(2*n), counting reads, additions and the return.
    let expanded = |n| {
        certificate(&format!(
            "const a=x?y:z,b=x?y:z,c=x?y:z,d=x?y:z;return {}",
            vec!["a"; n].join("+")
        ))
    };
    assert!(expanded(3).is_some());
    assert!(expanded(4).is_none());
    let nest = |n| certificate(&format!("return {}x<y{}", "(".repeat(n), ")".repeat(n)));
    assert!(nest(MAX_NESTING).is_some());
    assert!(nest(MAX_NESTING + 1).is_none());
}
