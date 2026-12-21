use super::{Builder, Node, Result, quote, unsupported};

fn target(n: Node<'_>) -> Node<'_> {
    match n.js_kind() {
        "AssignmentPattern" => n.get("left"),
        "RestElement" => n.get("argument"),
        _ => n,
    }
}

impl<'a> Builder<'a, '_> {
    // Property references in assignment patterns are evaluated before
    // getting the corresponding value (even before the iterator's next).
    fn reference_width(&mut self, pattern: Node<'a>, initial: bool) -> Result<usize> {
        let lhs = target(pattern);
        if !initial && lhs.js_kind() == "MemberExpression" {
            self.reference(lhs)?;
            Ok(2)
        } else if !initial && self.script && lhs.js_kind() == "Identifier" {
            self.emit(format!(".resolveName {}", quote(lhs.identifier()?)));
            Ok(1)
        } else {
            Ok(0)
        }
    }

    fn store(&mut self, pattern: Node<'a>, initial: bool, width: usize) -> Result<()> {
        let lhs = target(pattern);
        if pattern.js_kind() == "AssignmentPattern" {
            let assigned = self.label();
            self.emit(".dup 0");
            self.jump(".branch .defined", assigned);
            self.emit(".pop");
            self.named(pattern.get("right"), lhs.text())?;
            self.mark(assigned);
        }
        if width == 0 {
            self.pattern(lhs, initial)
        } else {
            if width == 1 {
                self.emit(format!(".storeName {}", quote(lhs.identifier()?)));
            } else {
                self.emit(".put");
            }
            self.emit(".pop");
            Ok(())
        }
    }

    fn array_pattern(&mut self, n: Node<'a>, initial: bool) -> Result<()> {
        self.emit(".iterate");
        self.depth += 1;
        for elem in n.list("elements") {
            if elem.js_kind() == "Elision" {
                self.emit(".elision");
                continue;
            }
            let width = self.reference_width(elem, initial)?;
            self.emit(if elem.js_kind() == "RestElement" {
                ".collect"
            } else {
                ".take"
            });
            self.store(elem, initial, width)?;
        }
        self.leave();
        Ok(())
    }

    fn object_pattern(&mut self, n: Node<'a>, initial: bool) -> Result<()> {
        self.emit(".requireBase");
        let mut retained = 0;
        for p in n.list("properties") {
            if p.js_kind() == "RestElement" {
                let width = self.reference_width(p, initial)?;
                if width > 0 {
                    for _ in 0..=retained {
                        self.emit(format!(".dup {}", retained + width));
                    }
                }
                self.emit(format!(".objectRest {retained}"));
                self.store(p, initial, width)?;
                if width == 0 {
                    return Ok(());
                }
                break;
            }
            self.property_name(p)?;
            retained += 1;
            let dest = p.get("value");
            let width = self.reference_width(dest, initial)?;
            self.emit(format!(".dup {}", retained + width));
            self.emit(format!(".dup {}", 1 + width));
            self.emit(".get");
            self.store(dest, initial, width)?;
        }
        for _ in 0..=retained {
            self.emit(".pop");
        }
        Ok(())
    }

    pub(super) fn pattern(&mut self, n: Node<'a>, initial: bool) -> Result<()> {
        match n.js_kind() {
            "Identifier" => {
                let op = if initial { ".init" } else { ".write" };
                self.emit(format!("{op} {}", quote(n.identifier()?)));
            }
            "AssignmentPattern" => self.store(n, initial, 0)?,
            "ArrayPattern" => self.array_pattern(n, initial)?,
            "ObjectPattern" => self.object_pattern(n, initial)?,
            "MemberExpression" if !initial => {
                self.reference(n)?;
                self.emit(".dup 2");
                self.emit(".put");
                self.emit(".pop");
                self.emit(".pop");
            }
            _ => return Err(unsupported(n)),
        }
        Ok(())
    }
}
