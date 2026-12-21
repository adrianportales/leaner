//! Inline synchronous callbacks with lexical access to outer cells.
//! There is no escaping function object. A private labelled block returns
//! to the method, unwinding any finally clauses on the way out.
use super::{Aggregate, Node, Result, Scope, UNDEFINED, sequence, unsupported, vectors};

const ZERO: &str = "(.lit (.number .zero))";
const NEG_ONE: &str = "(.lit (.number (.ofInt (-1))))";

fn contains(e: Node, test: fn(Node) -> bool) -> bool {
    test(e) || e.children().any(|n| contains(n, test))
}

fn cannot_inline(f: Node) -> bool {
    // Ordinary functions have their own arguments object, and var has
    // function scope. Both need a separate invocation frame.
    match f.kind() {
        "ArrowFunctionExpression" => (),
        "FunctionExpression"
            if !f.has("id")
                && !contains(f, |n| n.kind() == "Identifier" && n.text() == "arguments") => {}
        _ => return true,
    }
    contains(f.get("body"), |n| {
        n.kind() == "VariableDeclaration" && n.declaration_kind() == "var"
    })
}

impl Scope<'_> {
    fn invoke<'b>(
        &'b self,
        f: Node<'b>,
        values: &[String],
        receiver: &Aggregate<'b>,
        steps: &mut Vec<String>,
    ) -> Result<String> {
        if cannot_inline(f) {
            return Err(unsupported(f));
        }
        let output = self.temp();
        steps.push(format!("(.declare \"{output}\" true {UNDEFINED})"));
        let mut child: Scope<'b> = self.clone();
        child.callback_result = Some(output.clone());
        let mut parts = Vec::new();
        for (i, param) in f.list("params").into_iter().enumerate() {
            let name = param.identifier()?;
            let value = values.get(i).map_or(UNDEFINED, String::as_str);
            let index = child.locals.len();
            if i == values.len() {
                // The last actual argument names the same live array.
                child.aggregates.insert(index, receiver.clone());
            } else if i + 1 == values.len() && !child.unsafe_writes.contains(name) {
                child.numeric.insert(index);
            }
            child.locals.push(name);
            parts.push(format!("(.declare \"{name}\" true {value})"));
        }
        let body = f.get("body");
        if body.kind() == "BlockStatement" {
            parts.push(format!("(.block {})", child.block(body)?));
        } else {
            let value = child.expr(body, &mut parts)?;
            parts.push(format!("(.assign \"{output}\" {value})"));
        }
        self.fresh.set(child.fresh.get());
        steps.push(format!(
            "(.label \"{output}\" (.block {}))",
            sequence(&parts)
        ));
        Ok(output)
    }

    pub(super) fn iterate_method(
        &self,
        e: Node,
        dest: Option<&str>,
        steps: &mut Vec<String>,
    ) -> Result<String> {
        let (obj, name) = vectors::method(e).ok_or_else(|| unsupported(e))?;
        let Some(a) = self.data(obj, steps)? else {
            return Err(unsupported(obj));
        };
        if !(a.ordinary_array() || a.typed.is_some() && dest.is_none()) {
            return Err(unsupported(e));
        }
        let args = e.list("arguments");
        let (f, extra) = args.split_first().ok_or_else(|| unsupported(e))?;
        let reduce = matches!(name, "reduce" | "reduceRight");
        let reverse = matches!(name, "reduceRight" | "findLast" | "findLastIndex");
        if name == "map"
            && a.vector.is_some()
            && contains(*f, |n| {
                vectors::resizer(n).is_some_and(|(_, op)| op != "push" && op != "unshift")
            })
        {
            // Removing a yet-unvisited element can make map return a sparse array.
            return Err(unsupported(e));
        }
        let mut initial = None;
        for (i, arg) in extra.iter().enumerate() {
            let value = self.expr(*arg, steps)?;
            if reduce && i == 0 {
                initial = Some(self.save(steps, value));
            } else {
                steps.push(format!("(.evaluate {value})"));
            }
        }
        // Read length once after argument evaluation. A later callback
        // may delete entries or add new ones beyond this upper bound.
        let length = self.save(steps, a.length());
        let counter = self.temp();
        let i = format!("(.read \"{counter}\")");
        let (start, guard, next) = if reverse {
            (
                format!("(.unary .dec {length})"),
                format!("(.bin .ge {i} {ZERO})"),
                "dec",
            )
        } else {
            (ZERO.into(), format!("(.bin .lt {i} {length})"), "inc")
        };
        let update = format!("(.assign \"{counter}\" (.unary .{next} {i}))");
        steps.push(format!("(.declare \"{counter}\" true {start})"));
        let out = self.temp();
        let result = format!("(.read \"{out}\")");
        let first = reduce && initial.is_none();
        let seed = if first {
            steps.push(format!("(.branch {guard} .skip (.raise .typeError))"));
            a.select(&i)
        } else {
            initial.unwrap_or_else(|| match name {
                "some" => "(.lit (.bool false))".into(),
                "every" => "(.lit (.bool true))".into(),
                "findIndex" | "findLastIndex" => NEG_ONE.into(),
                _ => UNDEFINED.into(),
            })
        };
        steps.push(format!("(.declare \"{out}\" true {seed})"));
        if first {
            steps.push(update.clone());
        }
        if let Some(dest) = dest {
            steps.push(format!("(.makeArray {dest} (.literal []))"));
        }
        let mut body = Vec::new();
        let slot = self.save_slot(&mut body, a.select(&i));
        let current = format!("(.read \"{slot}\")");
        let values = if reduce {
            vec![result.clone(), current.clone(), i.clone()]
        } else {
            vec![current.clone(), i.clone()]
        };
        let value = self.invoke(*f, &values, &a, &mut body)?;
        let read = format!("(.read \"{value}\")");
        let stop = |v: &str| format!("(.seq (.assign \"{out}\" {v}) .breakLoop)");
        body.push(match name {
            "reduce" | "reduceRight" => format!("(.assign \"{out}\" {read})"),
            "some" => format!("(.branch {read} {} .skip)", stop("(.lit (.bool true))")),
            "every" => format!("(.branch {read} .skip {})", stop("(.lit (.bool false))")),
            "find" | "findLast" => format!("(.branch {read} {} .skip)", stop(&current)),
            "findIndex" | "findLastIndex" => format!("(.branch {read} {} .skip)", stop(&i)),
            "forEach" => ".skip".into(),
            "map" | "filter" => {
                let dest = dest.ok_or_else(|| unsupported(e))?;
                let append =
                    |v: &str| format!("(.makeArray {dest} (.concat [{dest}, (.slots [\"{v}\"])]))");
                if name == "map" {
                    append(&value)
                } else {
                    format!("(.branch {read} {} .skip)", append(&slot))
                }
            }
            _ => return Err(unsupported(e)),
        });
        let mut body = sequence(&body);
        if a.vector.is_some() && !name.starts_with("find") {
            body = format!("(.branch (.bin .lt {i} {}) {body} .skip)", a.length());
        }
        steps.push(format!("(.forLoop {guard} {body} {update})"));
        Ok(result)
    }
}
