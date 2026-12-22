//! Propose witnesses only. Lean independently checks the entire byte list,
//! entry, derivation and definitional equality to the actual emitted body.
use crate::ast::Node;
use crate::names::safe_name;

const GRANT: &str = "export function grant(available, requested) {\n    if (available <= 0n || requested <= 0n)\n        return 0n;\n    return requested <= available ? requested : available;\n}\n";

pub(super) struct Witness {
    pub modules: Vec<&'static str>,
    pub theorem: String,
}

fn operator(token: &str) -> Option<&'static str> {
    Some(match token {
        "+" => "add",
        "-" => "sub",
        "*" => "mul",
        "/" => "div",
        "%" => "rem",
        _ => return None,
    })
}

// Produce both canonical spelling and a proposed independent source tree.
fn formula(e: Node, a: &str, b: &str) -> Option<(String, String)> {
    arithmetic(e, a, b, None)
}

fn arithmetic(e: Node, a: &str, b: &str, local: Option<&str>) -> Option<(String, String)> {
    match e.kind() {
        "Identifier" if e.text() == a => Some((a.into(), ".first".into())),
        "Identifier" if e.text() == b => Some((b.into(), ".second".into())),
        "Identifier" if Some(e.text()) == local => Some((e.text().into(), ".bound".into())),
        "bigint" if !e.non_decimal() => {
            Some((format!("{}n", e.text()), format!("(.lit {})", e.text())))
        }
        "BinaryExpression" => {
            let token = e.operator();
            let op = operator(token)?;
            let (l, x) = arithmetic(e.get("left"), a, b, local)?;
            let (r, y) = arithmetic(e.get("right"), a, b, local)?;
            Some((
                format!("({l} {token} {r})"),
                format!("(.binary .{op} {x} {y})"),
            ))
        }
        _ => None,
    }
}

fn comparison(test: Node, a: &str, b: &str) -> Option<String> {
    if test.kind() != "BinaryExpression" {
        return None;
    }
    let op = comparison_operator(test.operator())?;
    let (_, x) = formula(test.get("left"), a, b)?;
    let (_, y) = formula(test.get("right"), a, b)?;
    Some(format!(".{op} {x} {y}"))
}

fn comparison_operator(token: &str) -> Option<&'static str> {
    Some(match token {
        "<" => "lt",
        "<=" => "le",
        ">" => "gt",
        ">=" => "ge",
        "===" => "strictEq",
        "!==" => "strictNe",
        "==" => "eq",
        "!=" => "ne",
        _ => return None,
    })
}

fn predicate(e: Node, a: &str, b: &str) -> Option<String> {
    if e.kind() == "ConditionalExpression" {
        let test = comparison(e.get("test"), a, b)?;
        let (_, yes) = formula(e.get("consequent"), a, b)?;
        let (_, no) = formula(e.get("alternate"), a, b)?;
        Some(format!("(.choose {test} {yes} {no})"))
    } else {
        Some(format!("(.compare {})", comparison(e, a, b)?))
    }
}

fn branch(source: &str, name: &str, a: &str, b: &str, body: &[Node]) -> Option<Witness> {
    fn arm(node: Node, a: &str, b: &str) -> Option<String> {
        let ret = if node.kind() == "BlockStatement" {
            let items = node.list("body");
            let [ret] = items.as_slice() else { return None };
            *ret
        } else {
            node
        };
        if ret.kind() != "ReturnStatement" {
            return None;
        }
        Some(formula(ret.child("argument")?, a, b)?.1)
    }
    let (first, rest) = body.split_first()?;
    let (style, other) = match (first.child("alternate"), rest) {
        (Some(alt), []) => ("ifElse", alt),
        (None, [ret]) if ret.kind() == "ReturnStatement" => ("early", *ret),
        _ => return None,
    };
    let test = comparison(first.get("test"), a, b)?;
    let yes = arm(first.get("consequent"), a, b)?;
    let no = arm(other, a, b)?;
    Some(witness(
        "Branch",
        source,
        name,
        "Branch.Correct",
        &format!(" \"{a}\" \"{b}\" .{style} (.choose {test} {yes} {no})"),
        "Branch.certify (by decide) rfl",
    ))
}

pub(super) fn propose(source: &str, name: &str, f: Node) -> Option<Witness> {
    canonical(source, name, f).or_else(|| named_export(source, name, f))
}

fn compact(source: &str) -> Option<String> {
    if !source.is_ascii() || source.contains("//") || source.contains("/*") {
        return None;
    }
    // The filter selects a candidate. Lean reads the original bytes.
    Some(
        source
            .chars()
            .filter(|c| !matches!(c, ' ' | '\r' | '\n' | '\t'))
            .collect(),
    )
}

fn returned(f: Node<'_>) -> Option<(&str, &str, Node<'_>)> {
    if f.kind() != "FunctionDeclaration" {
        return None;
    }
    let params = f.list("params");
    let [x, y] = params.as_slice() else {
        return None;
    };
    let body = f.get("body").list("body");
    let [stmt] = body.as_slice() else { return None };
    if stmt.kind() != "ReturnStatement" {
        return None;
    }
    Some((
        x.identifier().ok()?,
        y.identifier().ok()?,
        stmt.child("argument")?,
    ))
}

pub(super) fn compose(source: &str, name: &str, f: Node, helper: Node) -> Option<Witness> {
    let (x, y, call) = returned(f)?;
    let (u, v, body) = returned(helper)?;
    let callee = helper.child("id")?.identifier().ok()?;
    if call.kind() != "CallExpression"
        || call.get("callee").identifier().ok()? != callee
        || [x, y].contains(&callee)
        || f.child("id")?.identifier().ok()? != name
    {
        return None;
    }
    let args = call.list("arguments");
    let [left, right] = args.as_slice() else {
        return None;
    };
    let compact = compact(source)?;
    let (first, second) = compact.split_once(";}")?;
    let second = second.strip_suffix(";}")?;
    let (entry, private) = if first.starts_with("export") {
        (first, second)
    } else {
        (second, first)
    };
    let call_text = entry.strip_prefix(&format!("exportfunction{name}({x},{y}){{return"))?;
    let expr = private.strip_prefix(&format!("function{callee}({u},{v}){{return"))?;
    if call_text.matches(',').count() != 1
        || expr.contains(',')
        || !call_text
            .bytes()
            .chain(expr.bytes())
            .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%,".contains(&c))
    {
        return None;
    }
    let (_, body) = formula(body, u, v)?;
    let (_, left) = formula(*left, x, y)?;
    let (_, right) = formula(*right, x, y)?;
    Some(witness(
        "Compose",
        source,
        name,
        "Compose.Correct",
        &format!(" \"{x}\" \"{y}\" \"{callee}\" \"{u}\" \"{v}\" {body} {left} {right}"),
        "Compose.certify (by decide) rfl",
    ))
}

fn boolean(e: Node, a: &str, b: Option<&str>) -> Option<String> {
    match e.kind() {
        "Identifier" if e.text() == a => Some(".first".into()),
        "Identifier" if Some(e.text()) == b => Some(".second".into()),
        "boolean" => Some(format!("(.lit {})", e.text())),
        "UnaryExpression" if e.operator() == "!" => {
            Some(format!("(.neg {})", boolean(e.get("argument"), a, b)?))
        }
        "LogicalExpression" => {
            let op = match e.operator() {
                "&&" => "conj",
                "||" => "disj",
                _ => return None,
            };
            let left = boolean(e.get("left"), a, b)?;
            let right = boolean(e.get("right"), a, b)?;
            Some(format!("(.{op} {left} {right})"))
        }
        _ => None,
    }
}

// Direct equality admits every modeled primitive pair. Nested arithmetic
// comparisons continue to use the BigInt expression checker.
fn equality(text: &str, e: Node, entry: &str, a: &str, b: &str) -> Option<&'static str> {
    let (left, right, op) = match e.kind() {
        "BinaryExpression" => {
            let op = match e.operator() {
                "===" => "strictEq",
                "!==" => "strictNe",
                _ => return None,
            };
            (e.get("left"), e.get("right"), op)
        }
        "CallExpression" if ![entry, a, b].contains(&"Object") => {
            if !text.trim_start_matches('(').starts_with("Object.is(") || text.contains(",)") {
                return None;
            }
            let args = e.list("arguments");
            let [x, y] = args.as_slice() else {
                return None;
            };
            (*x, *y, "sameValue")
        }
        _ => return None,
    };
    (left.identifier().ok()? == a && right.identifier().ok()? == b).then_some(op)
}

fn unary(text: &str, e: Node, entry: &str, param: &str) -> Option<&'static str> {
    let (arg, op) = match e.kind() {
        "UnaryExpression" => {
            let arg = e.get("argument");
            match e.operator() {
                "typeof" => (arg, "typeOf"),
                "void" => (arg, "voidOp"),
                "!" if arg.kind() == "UnaryExpression" && arg.operator() == "!" => {
                    (arg.get("argument"), "doubleNeg")
                }
                "!" => (arg, "neg"),
                _ => return None,
            }
        }
        "CallExpression" => {
            let args = e.list("arguments");
            let [arg] = args.as_slice() else { return None };
            let text = text.trim_start_matches('(');
            if text.contains(",)") {
                return None;
            }
            let op = match e.get("callee").kind() {
                "Identifier"
                    if text.starts_with("Boolean(") && ![entry, param].contains(&"Boolean") =>
                {
                    "boolean"
                }
                "MemberExpression" if ![entry, param].contains(&"Number") => {
                    ["isSafeInteger", "isInteger", "isNaN", "isFinite"]
                        .into_iter()
                        .find(|op| text.starts_with(&format!("Number.{op}(")))?
                }
                _ => return None,
            };
            (*arg, op)
        }
        _ => return None,
    };
    (arg.identifier().ok()? == param).then_some(op)
}

// A Number leaf records the parser's proposed binary64 word. The Lean
// checker independently converts the full decimal integer from the bytes.
fn primitive_arithmetic(e: Node, x: &str, y: Option<&str>) -> Option<String> {
    match e.kind() {
        "Identifier" if e.text() == x => Some(".first".into()),
        "Identifier" if Some(e.text()) == y => Some(".second".into()),
        "number" if !e.non_decimal() => Some(format!("(.number 0x{})", e.text())),
        "bigint" if !e.non_decimal() => Some(format!("(.bigint {})", e.text())),
        "BinaryExpression" => {
            let op = operator(e.operator())?;
            let l = primitive_arithmetic(e.get("left"), x, y)?;
            let r = primitive_arithmetic(e.get("right"), x, y)?;
            Some(format!("(.binary .{op} {l} {r})"))
        }
        _ => None,
    }
}

// Use binding identity first. A parameter named Infinity, NaN or undefined
// hides the global value even when its argument was omitted.
fn conditional(e: Node, x: &str, y: Option<&str>) -> Option<String> {
    let child = |key| conditional(e.get(key), x, y);
    match e.kind() {
        "Identifier" if e.text() == x => Some(".first".into()),
        "Identifier" if Some(e.text()) == y => Some(".second".into()),
        "Identifier" => match e.text() {
            "undefined" => Some(".undefined".into()),
            "NaN" => Some(".nan".into()),
            "Infinity" => Some(".infinity".into()),
            _ => None,
        },
        "null" => Some(".null".into()),
        "boolean" => Some(format!("(.bool {})", e.text())),
        "number" | "bigint" => primitive_arithmetic(e, x, y),
        "UnaryExpression" if e.operator() == "!" => {
            Some(format!("(.negated {})", child("argument")?))
        }
        "BinaryExpression" | "LogicalExpression" => {
            let op = match e.operator() {
                "&&" => "andThen",
                "||" => "orElse",
                "??" => "coalesce",
                t => comparison_operator(t).or_else(|| operator(t))?,
            };
            Some(format!(
                "(.binary .{op} {} {})",
                child("left")?,
                child("right")?
            ))
        }
        "ConditionalExpression" => Some(format!(
            "(.choose {} {} {})",
            child("test")?,
            child("consequent")?,
            child("alternate")?
        )),
        _ => None,
    }
}

fn compound<'a>(expr: Node<'a>, name: &str) -> Option<(&'a str, Node<'a>)> {
    if expr.kind() != "AssignmentExpression" || expr.get("left").identifier().ok()? != name {
        return None;
    }
    let rhs = expr.get("right");
    if expr.operator() != "=" {
        return Some((expr.operator().strip_suffix('=')?, rhs));
    }
    if rhs.kind() != "BinaryExpression" || rhs.get("left").identifier().ok()? != name {
        return None;
    }
    Some((rhs.operator(), rhs.get("right")))
}

fn counter_loop(source: &str, name: &str, x: &str, text: &str, body: &[Node]) -> Option<Witness> {
    let [decl, loop_stmt, ret] = body else {
        return None;
    };
    if decl.kind() != "VariableDeclaration"
        || decl.declaration_kind() != "let"
        || loop_stmt.kind() != "WhileStatement"
        || ret.kind() != "ReturnStatement"
        || text.matches(';').count() != 4
        || !text
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%>={};".contains(&c))
    {
        return None;
    }
    let bindings = decl.list("declarations");
    let [d] = bindings.as_slice() else {
        return None;
    };
    let acc = d.get("id").identifier().ok()?;
    let seed = d.child("init")?;
    let test = loop_stmt.get("test");
    let block = loop_stmt.get("body");
    if seed.kind() != "bigint"
        || seed.non_decimal()
        || test.kind() != "BinaryExpression"
        || test.operator() != ">"
        || test.get("left").identifier().ok()? != x
        || !decimal_bigint(test.get("right"), "0")
        || block.kind() != "BlockStatement"
        || ret.child("argument")?.identifier().ok()? != acc
    {
        return None;
    }
    let stmts = block.list("body");
    let [update, dec] = stmts.as_slice() else {
        return None;
    };
    if update.kind() != "ExpressionStatement" || dec.kind() != "ExpressionStatement" {
        return None;
    }
    let (token, right) = compound(update.get("expression"), acc)?;
    if right.identifier().ok()? != x {
        return None;
    }
    let op = operator(token)?;
    let dec = dec.get("expression");
    let style = if dec.kind() == "UpdateExpression"
        && dec.operator() == "--"
        && dec.get("argument").identifier().ok()? == x
    {
        if dec.prefix() { "predec" } else { "postfix" }
    } else {
        let ("-", one) = compound(dec, x)? else {
            return None;
        };
        if !decimal_bigint(one, "1") {
            return None;
        }
        "subtract"
    };
    Some(witness(
        "While",
        source,
        name,
        "While.Correct",
        &format!(" \"{x}\" \"{acc}\" {} .{op} .{style}", seed.text()),
        "While.certify (by decide +kernel) rfl",
    ))
}

fn decimal_bigint(e: Node, digits: &str) -> bool {
    e.kind() == "bigint" && !e.non_decimal() && e.text() == digits
}

fn rest_fold(source: &str, name: &str, f: Node, param: Node, compact: &str) -> Option<Witness> {
    let xs = param.get("argument").identifier().ok()?;
    let text = compact
        .strip_prefix(&format!("exportfunction{name}(...{xs}){{"))?
        .strip_suffix('}')?;
    if text.matches(';').count() != 3
        || !text
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%={};".contains(&c))
    {
        return None;
    }
    let body = f.get("body").list("body");
    let [decl, for_of, ret] = body.as_slice() else {
        return None;
    };
    if decl.kind() != "VariableDeclaration"
        || decl.declaration_kind() != "let"
        || for_of.kind() != "ForOfStatement"
        || ret.kind() != "ReturnStatement"
        || for_of.get("right").identifier().ok()? != xs
    {
        return None;
    }
    let bindings = decl.list("declarations");
    let [binding] = bindings.as_slice() else {
        return None;
    };
    let seed = binding.child("init")?;
    let acc = binding.get("id").identifier().ok()?;
    let left = for_of.get("left");
    if seed.kind() != "bigint"
        || seed.non_decimal()
        || ret.child("argument")?.identifier().ok()? != acc
        || left.kind() != "VariableDeclaration"
        || left.declaration_kind() != "const"
        || for_of.get("body").kind() != "BlockStatement"
    {
        return None;
    }
    let item = left
        .list("declarations")
        .first()?
        .get("id")
        .identifier()
        .ok()?;
    let stmts = for_of.get("body").list("body");
    let [update] = stmts.as_slice() else {
        return None;
    };
    if xs == item || acc == item || acc == xs || update.kind() != "ExpressionStatement" {
        return None;
    }
    let (token, right) = compound(update.get("expression"), acc)?;
    if right.identifier().ok()? != item {
        return None;
    }
    let op = operator(token)?;
    Some(witness(
        "Fold",
        source,
        name,
        "Fold.Correct",
        &format!(" \"{xs}\" \"{acc}\" \"{item}\" {} .{op}", seed.text()),
        "Fold.certify (by decide +kernel) rfl",
    ))
}

/// Propose a single export over a mapped project write. Only the proposal
/// inspects a stripped body. The witness below includes every original byte.
pub(crate) fn mapped_unary(source: &str, stem: &str, root: Node) -> Option<(String, String)> {
    if stem.is_empty()
        || !stem
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
    {
        return None;
    }
    let items = root.list("body");
    let [decl] = items.as_slice() else {
        return None;
    };
    if decl.kind() != "ExportNamedDeclaration" {
        return None;
    }
    let f = decl.child("declaration")?;
    if f.kind() != "FunctionDeclaration" {
        return None;
    }
    let name = f.child("id")?.identifier().ok()?;
    let params = f.list("params");
    let [x] = params.as_slice() else { return None };
    let param = x.identifier().ok()?;
    let body = f.get("body").list("body");
    let [stmt] = body.as_slice() else { return None };
    if stmt.kind() != "ReturnStatement" {
        return None;
    }
    let plain = source.strip_suffix(&format!("\n//# sourceMappingURL={stem}.js.map"))?;
    let compact = compact(plain)?;
    let expr = compact
        .strip_prefix(&format!("exportfunction{name}({param}){{return"))?
        .strip_suffix(";}")?;
    let op = unary(expr, stmt.child("argument")?, name, param)?;
    let proof = named_witness(
        "MappedUnary",
        source,
        name,
        "MappedUnary.Correct",
        &format!(" \"{stem}\" \"{param}\" .{op}"),
        "MappedUnary.certify (by decide +kernel) rfl",
        "project_correct",
    );
    Some((name.into(), proof.theorem))
}

fn named_export(source: &str, name: &str, f: Node) -> Option<Witness> {
    if f.kind() != "FunctionDeclaration" {
        return None;
    }
    let compact = compact(source)?;
    let params = f.list("params");
    let (a, b) = match params.as_slice() {
        [p] if p.kind() == "RestElement" => return rest_fold(source, name, f, *p, &compact),
        [x] => (x.identifier().ok()?, None),
        [x, y] => (x.identifier().ok()?, Some(y.identifier().ok()?)),
        _ => return None,
    };
    let args = b.map_or_else(|| a.to_string(), |b| format!("{a},{b}"));
    let text = compact
        .strip_prefix(&format!("exportfunction{name}({args}){{"))?
        .strip_suffix('}')?;
    let body = f.get("body").list("body");
    if b.is_none() && body.len() == 3 {
        return counter_loop(source, name, a, text, &body);
    }
    if body.first()?.kind() == "IfStatement" {
        if text.matches(';').count() != 2
            || !text
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%<>=!{};".contains(&c))
        {
            return None;
        }
        return branch(source, name, a, b?, &body);
    }
    let text = text.strip_suffix(';')?;
    let (stmt, before) = body.split_last()?;
    if stmt.kind() != "ReturnStatement" {
        return None;
    }
    let expression = stmt.child("argument")?;
    if let [decl] = before {
        let b = b?;
        if decl.kind() != "VariableDeclaration" || decl.declaration_kind() != "const" {
            return None;
        }
        let vars = decl.list("declarations");
        let [binding] = vars.as_slice() else {
            return None;
        };
        let z = binding.get("id").identifier().ok()?;
        let expressions = text.strip_prefix(&format!("const{z}="))?;
        let (left, right) = expressions.split_once(";return")?;
        if !left
            .bytes()
            .chain(right.bytes())
            .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%".contains(&c))
        {
            return None;
        }
        let (_, init) = formula(binding.child("init")?, a, b)?;
        let (_, body) = arithmetic(expression, a, b, Some(z))?;
        return Some(witness(
            "Binding",
            source,
            name,
            "Binding.Correct",
            &format!(" \"{a}\" \"{b}\" \"{z}\" {init} {body}"),
            "Binding.certify (by decide) rfl",
        ));
    }
    if !before.is_empty() {
        return None;
    }
    let expr = text.strip_prefix("return")?;
    if !expr
        .bytes()
        .all(|c| c.is_ascii_alphanumeric() || b"_$()+-*/%<>=!?:&|.,".contains(&c))
    {
        return None;
    }
    if b.is_none()
        && let Some(op) = unary(expr, expression, name, a)
    {
        return Some(witness(
            "Unary",
            source,
            name,
            "Unary.Correct",
            &format!(" \"{a}\" .{op}"),
            "Unary.certify (by decide) rfl",
        ));
    }
    if let Some(b) = b
        && let Some(op) = equality(expr, expression, name, a, b)
    {
        return Some(witness(
            "Equality",
            source,
            name,
            "Equality.Correct",
            &format!(" \"{a}\" \"{b}\" .{op}"),
            "Equality.certify (by decide) rfl",
        ));
    }
    // Keep existing BigInt theorems usable by their original names, e.g.
    // for compositional proofs about a separately compiled helper.
    let bigint = b.and_then(|second| infix(source, name, expression, a, second));
    if let Some(term) = primitive_arithmetic(expression, a, b) {
        let y = b.map_or_else(|| "none".to_owned(), |s| format!("(some \"{s}\")"));
        let mut arithmetic = named_witness(
            "Arithmetic",
            source,
            name,
            "Arithmetic.Correct",
            &format!(" \"{a}\" {y} {term}"),
            "Arithmetic.certify (by decide +kernel) rfl",
            if bigint.is_some() {
                "arithmetic_correct"
            } else {
                "correct"
            },
        );
        if let Some(mut primary) = bigint {
            primary.modules.append(&mut arithmetic.modules);
            primary.theorem.push_str(&arithmetic.theorem);
            return Some(primary);
        }
        return Some(arithmetic);
    }
    let specialized = bigint.or_else(|| {
        let parameters = match b {
            Some(b) => format!("(.two \"{a}\" \"{b}\")"),
            None => format!("(.one \"{a}\")"),
        };
        let term = boolean(expression, a, b)?;
        Some(witness(
            "BooleanExpr",
            source,
            name,
            "BooleanExpr.Correct",
            &format!(" {parameters} {term}"),
            "BooleanExpr.certify (by decide) rfl",
        ))
    });
    let term = conditional(expression, a, b)?;
    let y = b.map_or_else(|| "none".to_owned(), |s| format!("(some \"{s}\")"));
    let mut general = named_witness(
        "Conditional",
        source,
        name,
        "Conditional.Correct",
        &format!(" \"{a}\" {y} {term}"),
        "Conditional.certify (by decide +kernel) rfl",
        if specialized.is_some() {
            "conditional_correct"
        } else {
            "correct"
        },
    );
    if let Some(mut primary) = specialized {
        primary.modules.append(&mut general.modules);
        primary.theorem.push_str(&general.theorem);
        return Some(primary);
    }
    Some(general)
}

fn infix(source: &str, name: &str, expression: Node, a: &str, b: &str) -> Option<Witness> {
    let named = a != "a" || b != "b";
    let (term, module, claim, proof) = if let Some(body) = predicate(expression, a, b) {
        if named {
            (
                body,
                "Named",
                "Named.PredicateCorrect",
                "Named.certifyPredicate",
            )
        } else {
            (body, "Predicate", "Predicate.Correct", "Predicate.certify")
        }
    } else {
        let (_, term) = formula(expression, a, b)?;
        if named {
            (term, "Named", "Named.Correct", "Named.certify")
        } else {
            (term, "Infix", "Infix.Correct", "Infix.certify")
        }
    };
    let args = if named {
        format!(" \"{a}\" \"{b}\" {term}")
    } else {
        format!(" {term}")
    };
    Some(witness(
        module,
        source,
        name,
        claim,
        &args,
        &format!("{proof} (by decide) rfl"),
    ))
}

fn canonical(source: &str, name: &str, f: Node) -> Option<Witness> {
    let (module, predicate, proof) = match name {
        "negate" | "flip" => {
            let p = ["value", "x"].into_iter().find(|p| {
                source == format!("export function {name}({p}) {{\n    return !{p};\n}}\n")
            })?;
            (
                "Certified",
                "Certified.BooleanCorrect",
                format!("Certified.boolean (parameter := \"{p}\") (by decide) rfl"),
            )
        }
        "grant" if source == GRANT => (
            "Certified",
            "Certified.BigIntCorrect",
            "Certified.bigint (form := .grant) (by decide) rfl rfl".into(),
        ),
        _ => {
            if !name
                .strip_prefix("compute")?
                .bytes()
                .all(|b| b.is_ascii_digit())
            {
                return None;
            }
            let body = f.get("body").list("body");
            let [stmt] = body.as_slice() else {
                return None;
            };
            if stmt.kind() != "ReturnStatement" {
                return None;
            }
            let e = stmt.child("argument")?;
            let (text, term) = formula(e, "a", "b")?;
            if source == format!("export function {name}(a, b) {{\n    return {text};\n}}\n") {
                return Some(witness(
                    "Formula",
                    source,
                    name,
                    "Formula.Correct",
                    &format!(" {term}"),
                    "Formula.certify (by decide) rfl",
                ));
            }
            let token = e.operator();
            let op = operator(token)?;
            if source != format!("export function compute(a, b) {{\n    return a {token} b;\n}}\n")
            {
                return None;
            }
            (
                "Certified",
                "Certified.BigIntCorrect",
                format!("Certified.bigint (form := .compute .{op}) (by decide) rfl rfl"),
            )
        }
    };
    Some(witness(module, source, name, predicate, "", &proof))
}

fn witness(
    module: &'static str,
    source: &str,
    name: &str,
    predicate: &str,
    term: &str,
    proof: &str,
) -> Witness {
    named_witness(module, source, name, predicate, term, proof, "correct")
}

fn named_witness(
    module: &'static str,
    source: &str,
    name: &str,
    predicate: &str,
    term: &str,
    proof: &str,
    suffix: &str,
) -> Witness {
    let bytes = source
        .as_bytes()
        .chunks(16)
        .map(|line| {
            line.iter()
                .map(u8::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect::<Vec<_>>()
        .join(",\n      ");
    let target = safe_name(name);
    let theorem = format!(
        "
open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem {target}_{suffix} :
    {predicate}
      [{bytes}] \"{name}\"{term} «{target}» :=
  {proof}
"
    );
    Witness {
        modules: vec![module],
        theorem,
    }
}
