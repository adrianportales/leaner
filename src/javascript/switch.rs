//! A switch evaluates its discriminant outside a shared lexical scope.
//! Find the first matching case before executing any consequent. If no
//! selector matches, execution begins at default, wherever it occurs.
use super::{Node, Result, Scope, UNDEFINED, sequence, unsupported};

impl<'a> Scope<'a> {
    pub(super) fn switch(&mut self, s: Node<'a>) -> Result<String> {
        let mut outer = Vec::new();
        let value = self.expr(s.get("discriminant"), &mut outer)?;
        let key = self.temp();
        outer.push(format!("(.declare \"{key}\" false {value})"));

        let cases = s.list("cases");
        let base = self.locals.len();
        let mut body = Vec::new();
        for case in &cases {
            for stmt in case.list("consequent") {
                if stmt.kind() == "VariableDeclaration" && stmt.declaration_kind() != "var" {
                    let mutable = stmt.declaration_kind() == "let";
                    for d in stmt.list("declarations") {
                        for name in self.bind_lexical(d)? {
                            self.reserve_fields(name, &mut body);
                            body.push(format!("(.reserve \"{name}\" {mutable})"));
                        }
                    }
                }
            }
        }

        // #index stays undefined until a match. Comparisons against undefined
        // are false, which also covers a switch with no matching case/default.
        let index = self.temp();
        body.push(format!("(.declare \"{index}\" true {UNDEFINED})"));
        let unmatched = format!("(.bin .strictEq (.read \"{index}\") {UNDEFINED})");
        let mut default = None;
        for (i, case) in cases.iter().enumerate() {
            let select = format!("(.assign \"{index}\" (.lit (.bigint {i})))");
            if let Some(test) = case.child("test") {
                let mut check = Vec::new();
                let selector = self.expr(test, &mut check)?;
                check.push(format!(
                    "(.branch (.bin .strictEq (.read \"{key}\") {selector}) {select} .skip)"
                ));
                body.push(format!("(.branch {unmatched} {} .skip)", sequence(&check)));
            } else {
                default = Some(select);
            }
        }
        if let Some(select) = default {
            body.push(format!("(.branch {unmatched} {select} .skip)"));
        }
        for (i, case) in cases.iter().enumerate() {
            let mut parts = Vec::new();
            for stmt in case.list("consequent") {
                if stmt.kind() == "VariableDeclaration" && stmt.declaration_kind() != "var" {
                    if !matches!(stmt.declaration_kind(), "let" | "const") {
                        return Err(unsupported(stmt));
                    }
                    for d in stmt.list("declarations") {
                        if d.get("id").kind() != "Identifier" {
                            self.pattern(d, stmt.declaration_kind(), true, &mut parts)?;
                            continue;
                        }
                        let name = d.get("id").identifier()?;
                        let init = self.init_lexical(d, &mut parts, true)?;
                        parts.push(format!("(.initialize \"{name}\" {init})"));
                    }
                } else {
                    parts.push(self.stmt(stmt)?);
                }
            }
            if !parts.is_empty() {
                body.push(format!(
                    "(.branch (.bin .le (.read \"{index}\") (.lit (.bigint {i}))) {} .skip)",
                    sequence(&parts)
                ));
            }
        }
        self.truncate(base);
        outer.push(format!("(.switchDo {})", sequence(&body)));
        Ok(format!("(.block {})", sequence(&outer)))
    }
}
