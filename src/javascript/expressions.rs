//! Split effectful expressions into ordered statements and a residual pure
//! expression. No temporary spelling can be an ECMAScript identifier.
use super::{Node, Result, Scope, UNDEFINED, sequence, unsupported};

impl Scope<'_> {
    pub(super) fn temp(&self) -> String {
        let i = self.fresh.get();
        self.fresh.set(i + 1);
        format!("#{i}")
    }

    pub(super) fn save(&self, steps: &mut Vec<String>, value: String) -> String {
        let t = self.save_slot(steps, value);
        format!("(.read \"{t}\")")
    }

    pub(super) fn save_slot(&self, steps: &mut Vec<String>, value: String) -> String {
        let t = self.temp();
        steps.push(format!("(.declare \"{t}\" false {value})"));
        t
    }

    // A fixed-arity intrinsic can receive a dynamic list via spread. Read
    // missing slots as undefined, retaining the true length for casts whose
    // no-argument case differs from an explicit undefined.
    pub(super) fn spread_pair(
        &self,
        args: &[Node],
        steps: &mut Vec<String>,
    ) -> Result<Option<(String, Vec<String>)>> {
        if !args.iter().any(|arg| arg.kind() == "SpreadElement") {
            return Ok(None);
        }
        let a = self.vector_args(args, steps)?;
        let pair = (0..2)
            .map(|i| format!("(.arrayIndex {a} (.lit (.bigint {i})))"))
            .collect();
        Ok(Some((a, pair)))
    }

    // An earlier read or exception must take place before a later write/call.
    // Without effects the Lean expression evaluator already does this.
    fn ordered(
        &self,
        steps: &mut Vec<String>,
        left: String,
        right: Node,
    ) -> Result<(String, String)> {
        let mut after = Vec::new();
        let r = self.expr(right, &mut after)?;
        let l = if after.is_empty() {
            left
        } else {
            self.save(steps, left)
        };
        steps.extend(after);
        Ok((l, r))
    }

    fn conditional(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let guard = self.expr(e.get("test"), steps)?;
        let mut yes = Vec::new();
        let mut no = Vec::new();
        let y = self.expr(e.get("consequent"), &mut yes)?;
        let n = self.expr(e.get("alternate"), &mut no)?;
        if yes.is_empty() && no.is_empty() {
            return Ok(format!("(.choose {guard} {y} {n})"));
        }
        let t = self.temp();
        steps.push(format!("(.declare \"{t}\" true {UNDEFINED})"));
        yes.push(format!("(.assign \"{t}\" {y})"));
        no.push(format!("(.assign \"{t}\" {n})"));
        steps.push(format!(
            "(.branch {guard} {} {})",
            sequence(&yes),
            sequence(&no)
        ));
        Ok(format!("(.read \"{t}\")"))
    }

    fn logical(&self, e: Node, steps: &mut Vec<String>, target: Option<&str>) -> Result<String> {
        let left = self.expr(e.get("left"), steps)?;
        let mut taken = Vec::new();
        let right = self.expr(e.get("right"), &mut taken)?;
        let op = e.operator().trim_end_matches('=');
        if taken.is_empty() && target.is_none() {
            let tag = match op {
                "&&" => "andThen",
                "||" => "orElse",
                "??" => "coalesce",
                _ => return Err(unsupported(e)),
            };
            return Ok(format!("(.{tag} {left} {right})"));
        }
        let name = if let Some(name) = target {
            name.to_string()
        } else {
            let t = self.temp();
            steps.push(format!("(.declare \"{t}\" true {left})"));
            t
        };
        let value = format!("(.read \"{name}\")");
        let guard = match op {
            "&&" => value.clone(),
            "||" => format!("(.negated {value})"),
            "??" => format!("(.bin .eq {value} (.lit .null))"),
            _ => return Err(unsupported(e)),
        };
        taken.push(format!("(.assign \"{name}\" {right})"));
        steps.push(format!("(.branch {guard} {} .skip)", sequence(&taken)));
        Ok(value)
    }

    fn assignment(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let target = if e.kind() == "UpdateExpression" {
            e.get("argument")
        } else {
            e.get("left")
        };
        if let Some(value) = self.typed_assignment(e, target, steps)? {
            return Ok(value);
        }
        let name = self.destination(target, steps)?;
        let read = format!("(.read \"{name}\")");
        let mut result = read.clone();
        let value = match e.operator() {
            "++" | "--" => {
                if !e.prefix() {
                    result = self.save(steps, format!("(.unary .numeric {read})"));
                }
                let op = if e.operator() == "++" { "inc" } else { "dec" };
                format!("(.unary .{op} {read})")
            }
            "=" => self.expr(e.get("right"), steps)?,
            "&&=" | "||=" | "??=" => return self.logical(e, steps, Some(&name)),
            op => self.binary(e, op.trim_end_matches('='), read, e.get("right"), steps)?,
        };
        steps.push(format!("(.assign \"{name}\" {value})"));
        Ok(result)
    }

    pub(super) fn intrinsic(&self, name: &str) -> bool {
        !self.locals.contains(&name)
            && !self.globals.contains_key(name)
            && !self.constants.contains_key(name)
    }

    fn call(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let callee = e.get("callee");
        let args = e.list("arguments");
        if callee.kind() == "MemberExpression"
            && callee.get("object").kind() == "RegExp"
            && callee.get("property").identifier()? == "test"
        {
            let literal = callee.get("object");
            let pattern =
                super::regexp::compile(literal.units(), literal.text()).ok_or_else(|| {
                    literal.reject(
                        "JS_UNSUPPORTED",
                        "Unsupported regular expression syntax, flags or pattern size.",
                    )
                })?;
            let mut input = UNDEFINED.to_owned();
            for (i, arg) in args.into_iter().enumerate() {
                let value = self.expr(arg, steps)?;
                if i == 0 {
                    input = self.save(steps, value);
                } else {
                    steps.push(format!("(.evaluate {value})"));
                }
            }
            return Ok(format!("(.regexTest {pattern} {input})"));
        }
        if callee.kind() == "Identifier"
            && let Some(function) = self.globals.get(callee.text())
            && !self.locals.contains(&callee.text())
        {
            let name = &function.key;
            self.called.borrow_mut().insert(name.clone());
            let array = function.actuals || args.iter().any(|a| a.kind() == "SpreadElement");
            let input = if array {
                self.vector_args(&args, steps)?
            } else {
                let mut values = Vec::new();
                for arg in args {
                    let v = self.expr(arg, steps)?;
                    values.push(self.save(steps, v));
                }
                format!("[{}]", values.join(", "))
            };
            let t = self.temp();
            steps.push(format!("(.declare \"{t}\" true {UNDEFINED})"));
            let op = if array { "callArray" } else { "call" };
            steps.push(format!("(.{op} \"{t}\" \"{name}\" {input})"));
            return Ok(format!("(.read \"{t}\")"));
        }
        if let Some(value) = self.data_call(e, steps)? {
            return Ok(value);
        }
        if let Some(value) = self.primitive_method(e, None, steps)? {
            return Ok(value);
        }
        self.intrinsic_call(e, steps)
    }

    // ECMA calls evaluate *all* arguments before conversion, even if a
    // builtin ignores extras or converting its first argument will throw.
    fn intrinsic_call(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let callee = e.get("callee");
        let (base, name) = match callee.kind() {
            "Identifier" if self.intrinsic(callee.text()) => ("", callee.text()),
            "MemberExpression" if callee.get("object").kind() == "Identifier" => {
                let base = callee.get("object").identifier()?;
                if !self.intrinsic(base) {
                    return Err(unsupported(e));
                }
                (base, callee.get("property").identifier()?)
            }
            _ => return Err(unsupported(e)),
        };
        let args = e.list("arguments");
        if (base, name) == ("Date", "UTC") {
            return Ok(format!("(.dateUTC {})", self.vector_args(&args, steps)?));
        }
        if matches!(
            (base, name),
            ("Math", "min" | "max" | "hypot") | ("String", "fromCharCode" | "fromCodePoint")
        ) {
            return Ok(format!(
                "(.variadic .{name} {})",
                self.vector_args(&args, steps)?
            ));
        }
        let values = if let Some((a, values)) = self.spread_pair(&args, steps)? {
            if base.is_empty() && matches!(name, "String" | "Number") {
                let (op, empty) = if name == "String" {
                    ("toString", "(.string [])")
                } else {
                    ("number", "(.number .zero)")
                };
                return Ok(format!(
                    "(.choose (.arrayLength {a}) (.unary .{op} {}) (.lit {empty}))",
                    values[0]
                ));
            }
            values
        } else {
            let mut values = Vec::new();
            for arg in &args {
                let v = self.expr(*arg, steps)?;
                values.push(if args.len() > 1 {
                    self.save(steps, v)
                } else {
                    v
                });
            }
            values
        };
        let x = values.first().map_or(UNDEFINED, String::as_str);
        let y = values.get(1).map_or(UNDEFINED, String::as_str);
        let op = match (base, name) {
            ("", "String") if args.is_empty() => return Ok("(.lit (.string []))".into()),
            ("", "Number") if args.is_empty() => return Ok("(.lit (.number .zero))".into()),
            ("", "String") => "toString",
            ("", "Boolean") => "boolean",
            ("", "Number") => "number",
            ("", "BigInt") => "bigint",
            ("Date", "parse") => return Ok(format!("(.dateParse {x})")),
            ("", "encodeURI" | "decodeURI" | "encodeURIComponent" | "decodeURIComponent") => {
                return Ok(format!("(.uriOp .{name} {x})"));
            }
            ("Number", "isFinite" | "isNaN" | "isInteger" | "isSafeInteger") => name,
            ("", "isNaN" | "isFinite") => {
                return Ok(format!("(.unary .{name} (.unary .plus {x}))"));
            }
            ("" | "Number", "parseInt") => return Ok(format!("(.parseInt {x} {y})")),
            ("" | "Number", "parseFloat") => return Ok(format!("(.parseFloat {x})")),
            ("BigInt", "asIntN" | "asUintN") => {
                let width = args
                    .first()
                    .and_then(|arg| arg.constant())
                    .filter(|w| *w <= 65536.0)
                    .ok_or_else(|| unsupported(e))? as u32;
                return Ok(format!(
                    "(.unary (.narrowBigInt {} {width}) {y})",
                    name == "asIntN"
                ));
            }
            ("Math", "pow" | "atan2" | "imul") => {
                return Ok(format!("(.bin (.math .{name}) {x} {y})"));
            }
            ("Object", "is") => return Ok(format!("(.sameValue {x} {y})")),
            (
                "Math",
                "abs" | "ceil" | "floor" | "trunc" | "sign" | "round" | "clz32" | "fround"
                | "f16round" | "sqrt" | "exp" | "log" | "expm1" | "log1p" | "log2" | "log10"
                | "cbrt" | "sinh" | "cosh" | "tanh" | "asinh" | "acosh" | "atanh" | "sin" | "cos"
                | "tan" | "asin" | "acos" | "atan",
            ) => {
                return Ok(format!("(.unary (.math .{name}) {x})"));
            }
            _ => return Err(unsupported(e)),
        };
        Ok(format!("(.unary .{op} {x})"))
    }

    fn template(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        let chunks = e.list("quasis");
        let mut result = format!("(.lit (.string {:?}))", chunks[0].units());
        for (expr, chunk) in e.list("expressions").into_iter().zip(&chunks[1..]) {
            let (l, r) = self.ordered(steps, result, expr)?;
            result = format!(
                "(.bin .add (.bin .add {l} {r}) (.lit (.string {:?})))",
                chunk.units()
            );
        }
        Ok(result)
    }

    pub(super) fn expr(&self, e: Node, steps: &mut Vec<String>) -> Result<String> {
        if matches!(e.kind(), "MemberExpression" | "ComputedMember")
            && let Some(value) = self.aggregate_member(e, steps)?
        {
            return Ok(value);
        }
        Ok(match e.kind() {
            "Identifier" => {
                let id = e.text();
                if self.aggregate(id).is_some() {
                    return Err(e.reject("JS_UNSUPPORTED", "A local array or record may only be used through its supported properties or iterator."));
                } else if self.locals.contains(&id) {
                    format!("(.read \"{id}\")")
                } else if let Some(value) = self.constants.get(id) {
                    format!("(.lit {value})")
                } else if self.globals.contains_key(id) {
                    return Err(unsupported(e));
                } else {
                    match id {
                        "undefined" => UNDEFINED.into(),
                        "NaN" => "(.lit (.number .nan))".into(),
                        "Infinity" => "(.lit (.number .posInf))".into(),
                        _ => {
                            return Err(
                                e.reject("JS_FREE", format!("Unbound or external name: {id}."))
                            );
                        }
                    }
                }
            }
            "CallExpression" => self.call(e, steps)?,
            "ChainExpression" => self.chain(e.get("expression"), steps)?,
            "TemplateLiteral" => self.template(e, steps)?,
            "string" => format!("(.lit (.string {:?}))", e.units()),
            "ComputedMember"
                if e.has("property")
                    && self.numeric_key(e.get("property"))
                    && e.get("property").constant().is_none() =>
            {
                let object = self.expr(e.get("object"), steps)?;
                let (base, key) = self.ordered(steps, object, e.get("property"))?;
                format!("(.numericIndex {base} {key})")
            }
            "ComputedMember" if e.has("property") && e.get("property").kind() == "number" => {
                let index = e.get("property").constant().ok_or_else(|| unsupported(e))? as u64;
                format!(
                    "(.unary (.index {index}) {})",
                    self.expr(e.get("object"), steps)?
                )
            }
            "MemberExpression"
                if e.get("property").text() == "length"
                    && e.get("property").kind() == "Identifier" =>
            {
                format!("(.unary .length {})", self.expr(e.get("object"), steps)?)
            }
            "MemberExpression"
                if e.get("property").text() == "BYTES_PER_ELEMENT"
                    && e.get("object").kind() == "Identifier" =>
            {
                self.element_size(e)?
            }
            "MemberExpression"
                if e.get("object").kind() == "Identifier"
                    && e.get("object").text() == "Number"
                    && self.intrinsic("Number") =>
            {
                let word = match e.get("property").identifier()? {
                    "MAX_VALUE" => "7fefffffffffffff",
                    "MIN_VALUE" => "0000000000000001",
                    "MAX_SAFE_INTEGER" => "433fffffffffffff",
                    "MIN_SAFE_INTEGER" => "c33fffffffffffff",
                    "EPSILON" => "3cb0000000000000",
                    "POSITIVE_INFINITY" => "7ff0000000000000",
                    "NEGATIVE_INFINITY" => "fff0000000000000",
                    "NaN" => "7ff8000000000000",
                    _ => return Err(unsupported(e)),
                };
                format!("(.lit (.number (.ofBits 0x{word})))")
            }
            "MemberExpression"
                if e.get("object").kind() == "Identifier"
                    && e.get("object").text() == "Math"
                    && self.intrinsic("Math") =>
            {
                let word = match e.get("property").identifier()? {
                    "E" => "4005bf0a8b145769",
                    "LN10" => "40026bb1bbb55516",
                    "LN2" => "3fe62e42fefa39ef",
                    "LOG10E" => "3fdbcb7b1526e50e",
                    "LOG2E" => "3ff71547652b82fe",
                    "PI" => "400921fb54442d18",
                    "SQRT1_2" => "3fe6a09e667f3bcd",
                    "SQRT2" => "3ff6a09e667f3bcd",
                    _ => return Err(unsupported(e)),
                };
                format!("(.lit (.number (.ofBits 0x{word})))")
            }
            "null" => "(.lit .null)".into(),
            "boolean" => format!("(.lit (.bool {}))", e.text()),
            "number" => format!("(.lit (.number (.ofBits 0x{})))", e.text()),
            "bigint" => format!("(.lit (.bigint {}))", e.text()),
            "ConditionalExpression" => self.conditional(e, steps)?,
            "AssignmentExpression" | "UpdateExpression" => self.assignment(e, steps)?,
            "UnaryExpression" => {
                let arg = e.get("argument");
                if matches!(e.operator(), "+" | "-" | "~")
                    && let Some(slot) = self.date_slot(arg, steps)?
                {
                    let read = format!("(.read \"{slot}\")");
                    return Ok(match e.operator() {
                        "+" => read,
                        "-" => format!("(.unary .minus {read})"),
                        _ => format!("(.unary .bitNot {read})"),
                    });
                }
                let op = match e.operator() {
                    "!" => "negated",
                    "+" => "unary .plus",
                    "-" => "unary .minus",
                    "~" => "unary .bitNot",
                    "void" => "unary .voidOp",
                    "typeof" => "unary .typeOf",
                    _ => return Err(unsupported(e)),
                };
                format!("(.{op} {})", self.expr(e.get("argument"), steps)?)
            }
            "BinaryExpression" => {
                let left = self.expr(e.get("left"), steps)?;
                self.binary(e, e.operator(), left, e.get("right"), steps)?
            }
            "LogicalExpression" => self.logical(e, steps, None)?,
            "SequenceExpression" => {
                let exprs = e.list("expressions");
                let (last, before) = exprs.split_last().unwrap();
                for x in before {
                    let value = self.expr(*x, steps)?;
                    steps.push(format!("(.evaluate {value})"));
                }
                self.expr(*last, steps)?
            }
            _ => return Err(unsupported(e)),
        })
    }

    pub(super) fn binary(
        &self,
        e: Node,
        token: &str,
        left: String,
        right: Node,
        steps: &mut Vec<String>,
    ) -> Result<String> {
        let op = match token {
            "+" => "add",
            "-" => "sub",
            "*" => "mul",
            "/" => "div",
            "%" => "rem",
            "<" => "lt",
            "<=" => "le",
            ">" => "gt",
            ">=" => "ge",
            "===" | "!==" => "strictEq",
            "==" | "!=" => "eq",
            "&" => "bitAnd",
            "|" => "bitOr",
            "^" => "bitXor",
            "<<" => "shl",
            ">>" => "shr",
            ">>>" => "ushr",
            "**" if right.kind() == "UnaryExpression"
                && right.operator() == "-"
                && right.get("argument").kind() == "bigint" =>
            {
                return Ok(format!(
                    "(.powBigInt {left} (-{}))",
                    right.get("argument").text()
                ));
            }
            "**" if right.kind() == "bigint" => {
                return Ok(format!("(.powBigInt {left} {})", right.text()));
            }
            "**" => "power",
            _ => return Err(unsupported(e)),
        };
        let (l, r) = self.ordered(steps, left, right)?;
        let value = format!("(.bin .{op} {l} {r})");
        Ok(if matches!(token, "!=" | "!==") {
            format!("(.negated {value})")
        } else {
            value
        })
    }
}
