//! Deterministic Lean 4 printer. Only emitted terms and types request runtime imports.

use crate::ir::{
    BinaryOp, Binding, Expr, ExprKind, Model, NumberBinaryOp, NumberMode, NumberUnaryOp, Type,
    UnaryOp,
};
use crate::names::safe_name;
use sha2::{Digest, Sha256};
use std::fmt::Write;

impl NumberUnaryOp {
    fn lean(self) -> &'static str {
        match self {
            Self::Neg => "neg",
            Self::BitNot => "bitNot",
            Self::IsNaN => "isNaN",
            Self::IsFinite => "isFinite",
            Self::IsInteger => "isInteger",
            Self::IsSafeInteger => "isSafeInteger",
        }
    }
}

impl NumberBinaryOp {
    fn lean(self) -> &'static str {
        match self {
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::Rem => "rem",
            Self::Lt => "lt",
            Self::Le => "le",
            Self::Gt => "gt",
            Self::Ge => "ge",
            Self::LtInt => "ltInt",
            Self::LeInt => "leInt",
            Self::GtInt => "gtInt",
            Self::GeInt => "geInt",
            Self::StrictEq => "strictEq",
            Self::SameValue => "sameValue",
            Self::BitAnd => "bitAnd",
            Self::BitOr => "bitOr",
            Self::BitXor => "bitXor",
            Self::Shl => "shl",
            Self::Shr => "shr",
            Self::Ushr => "ushr",
        }
    }
}

struct Printer {
    out: String,
    mode: NumberMode,
    runtime_used: bool,
}

impl Printer {
    fn number(&mut self) {
        match self.mode {
            NumberMode::Js => {
                self.runtime_used = true;
                self.out.push_str("_root_.JS.Number");
            }
            NumberMode::Int => self.out.push_str("Int"),
            NumberMode::Reject => unreachable!("number passed subset checking in reject mode"),
        }
    }

    fn ty(&mut self, ty: &Type, qualifier: &str) {
        match ty {
            Type::BigInt => self.out.push_str("Int"),
            Type::Boolean => self.out.push_str("Bool"),
            Type::String => self.out.push_str("String"),
            Type::Number => self.number(),
            Type::Record(name) => write!(self.out, "{qualifier}«{name}»").unwrap(),
            Type::List(element) => {
                self.out.push_str("(List ");
                self.ty(element, qualifier);
                self.out.push(')');
            }
        }
    }

    fn param(&mut self, binding: &Binding) {
        write!(self.out, " («{}» : ", binding.name).unwrap();
        self.ty(&binding.ty, "");
        self.out.push(')');
    }

    fn signature(&mut self, keyword: &str, name: &str, params: &[Binding], ty: &Type) {
        write!(self.out, "{keyword} «{name}»").unwrap();
        for param in params {
            self.param(param);
        }
        self.out.push_str(" : ");
        self.ty(ty, "");
        self.out.push_str(" :=");
    }

    fn literal(&mut self, text: &str) {
        self.out.push('"');
        for ch in text.chars() {
            match ch {
                '"' => self.out.push_str("\\\""),
                '\\' => self.out.push_str("\\\\"),
                '\n' => self.out.push_str("\\n"),
                '\r' => self.out.push_str("\\r"),
                '\t' => self.out.push_str("\\t"),
                '\0'..='\x1f'
                | '\x7f'..='\u{9f}'
                | '\u{2028}'..='\u{202e}'
                | '\u{2066}'..='\u{2069}' => write!(self.out, "\\u{:04x}", ch as u32).unwrap(),
                // Lean's \u escape takes four hex digits. Keep non-BMP scalars as UTF-8.
                _ => self.out.push(ch),
            }
        }
        self.out.push('"');
    }

    fn line(&mut self, indent: usize) {
        self.out.push('\n');
        for _ in 0..indent {
            self.out.push_str("  ");
        }
    }

    fn number_op(&mut self, op: &str, args: &[&Expr], indent: usize) {
        self.out.push('(');
        self.number();
        write!(self.out, ".{op}").unwrap();
        for arg in args {
            self.out.push(' ');
            self.expr(arg, indent);
        }
        self.out.push(')');
    }

    fn binary(&mut self, op: BinaryOp, left: &Expr, right: &Expr, indent: usize) {
        let (symbol, decide) = match op {
            BinaryOp::BigIntDiv | BinaryOp::BigIntRem | BinaryOp::BigIntPow => {
                let name = match op {
                    BinaryOp::BigIntDiv => "tdiv",
                    BinaryOp::BigIntRem => "tmod",
                    _ => "pow",
                };
                write!(self.out, "(_root_.Int.{name} ").unwrap();
                self.expr(left, indent);
                if op == BinaryOp::BigIntPow {
                    self.out.push_str(" (_root_.Int.toNat ");
                    self.expr(right, indent);
                    self.out.push(')');
                } else {
                    self.out.push(' ');
                    self.expr(right, indent);
                }
                self.out.push(')');
                return;
            }
            BinaryOp::Add => ("+", false),
            BinaryOp::Sub => ("-", false),
            BinaryOp::Mul => ("*", false),
            BinaryOp::Concat => ("++", false),
            BinaryOp::And => ("&&", false),
            BinaryOp::Or => ("||", false),
            BinaryOp::Lt => ("<", true),
            BinaryOp::Le => ("≤", true),
            BinaryOp::Gt => (">", true),
            BinaryOp::Ge => ("≥", true),
            BinaryOp::Eq => ("=", true),
            BinaryOp::Ne => ("≠", true),
        };
        self.out.push_str(if decide { "(decide (" } else { "(" });
        self.expr(left, indent);
        write!(self.out, " {symbol} ").unwrap();
        self.expr(right, indent);
        self.out.push_str(if decide { "))" } else { ")" });
    }

    fn expr(&mut self, mut expr: &Expr, indent: usize) {
        // A long sequence of local updates stays on the same indentation level.
        while let ExprKind::Let {
            binding,
            value,
            body,
        } = &expr.kind
        {
            self.signature("let", &binding.name, &[], &binding.ty);
            self.out.push(' ');
            self.expr(value, indent);
            self.line(indent);
            expr = body;
        }
        match &expr.kind {
            ExprKind::Let { .. } => unreachable!(),
            ExprKind::Var(name) => write!(self.out, "«{name}»").unwrap(),
            ExprKind::Call(name, args) => {
                if args.is_empty() {
                    write!(self.out, "«{name}»").unwrap();
                    return;
                }
                write!(self.out, "(«{name}»").unwrap();
                for arg in args {
                    self.out.push(' ');
                    self.expr(arg, indent);
                }
                self.out.push(')');
            }
            ExprKind::Int(decimal) => write!(self.out, "({decimal} : Int)").unwrap(),
            ExprKind::Binary64(bits) => {
                self.out.push('(');
                self.number();
                write!(self.out, ".ofBits 0x{bits:016x})").unwrap();
            }
            ExprKind::NumberUnary(op, value) => self.number_op(op.lean(), &[value], indent),
            ExprKind::NumberBinary(op, left, right) => {
                self.number_op(op.lean(), &[left, right], indent)
            }
            ExprKind::Bool(value) => write!(self.out, "{value}").unwrap(),
            ExprKind::String(text) => self.literal(text),
            ExprKind::Unary(op, operand) => {
                self.out.push_str(match op {
                    UnaryOp::Neg => "(-",
                    UnaryOp::Not => "(!",
                });
                self.expr(operand, indent);
                self.out.push(')');
            }
            ExprKind::Binary(op, left, right) => self.binary(*op, left, right, indent),
            ExprKind::If { condition, yes, no } => {
                self.out.push_str("(if ");
                self.expr(condition, indent);
                self.out.push_str(" then");
                self.line(indent + 1);
                self.expr(yes, indent + 1);
                self.line(indent);
                self.out.push_str("else");
                self.line(indent + 1);
                self.expr(no, indent + 1);
                self.out.push(')');
            }
            ExprKind::Join {
                name,
                params,
                continuation,
                body,
            } => {
                self.signature("let", name, params, &expr.ty);
                self.line(indent + 1);
                self.expr(continuation, indent + 1);
                self.line(indent);
                self.expr(body, indent);
            }
            ExprKind::Get(record, field) => {
                self.out.push('(');
                self.expr(record, indent);
                write!(self.out, ".«{}»)", safe_name(field)).unwrap();
            }
            ExprKind::Record(fields) => {
                self.out.push_str("({ ");
                for (i, (name, value)) in fields.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    write!(self.out, "«{}» := ", safe_name(name)).unwrap();
                    self.expr(value, indent);
                }
                self.out.push_str(" } : ");
                self.ty(&expr.ty, "");
                self.out.push(')');
            }
            ExprKind::List(items) => {
                self.out.push_str("([");
                for (i, value) in items.iter().enumerate() {
                    if i > 0 {
                        self.out.push_str(", ");
                    }
                    self.expr(value, indent);
                }
                self.out.push_str("] : ");
                self.ty(&expr.ty, "");
                self.out.push(')');
            }
            ExprKind::Length(list) => {
                self.out.push('(');
                self.number();
                self.out.push_str(".ofNat (List.length ");
                self.expr(list, indent);
                self.out.push_str("))");
            }
            ExprKind::Fold {
                list,
                accumulator,
                item,
                body,
            } => {
                self.out.push_str("(List.foldl (fun");
                self.param(accumulator);
                self.param(item);
                self.out.push_str(" =>");
                self.line(indent + 1);
                self.expr(body, indent + 1);
                self.line(indent);
                write!(self.out, ") «{}» ", accumulator.name).unwrap();
                self.expr(list, indent);
                self.out.push(')');
            }
        }
    }
}

pub fn emit(model: &Model, text: &str, namespace: &str, numbers: NumberMode) -> String {
    let mut printer = Printer {
        out: format!("namespace {namespace}\n\nset_option autoImplicit false"),
        mode: numbers,
        runtime_used: false,
    };
    // Earlier fields are in scope in later field types, so qualify record references.
    let qualifier = format!("_root_.{namespace}.");
    for record in &model.records {
        write!(printer.out, "\n\nstructure «{}» where", record.name).unwrap();
        for (name, ty) in &record.fields {
            write!(printer.out, "\n  «{}» : ", safe_name(name)).unwrap();
            printer.ty(ty, &qualifier);
        }
    }
    for def in &model.definitions {
        printer.out.push_str("\n\n");
        printer.signature(
            "def",
            &def.name,
            def.params.as_deref().unwrap_or_default(),
            &def.value.ty,
        );
        printer.line(1);
        printer.expr(&def.value, 1);
    }
    writeln!(printer.out, "\n\nend {namespace}").unwrap();

    let mut module = String::new();
    let numeric_model = if printer.runtime_used {
        module.push_str("import Leaner.Runtime.Number\n\n");
        "number = JS.Number (binary64)."
    } else if numbers == NumberMode::Int {
        "ASSUMPTION: number = Int (no IEEE-754 rounding, non-finite values or signed zero)."
    } else {
        "number disabled."
    };
    module.push_str("-- Generated by Leaner. Edit the source TypeScript and regenerate.\n");
    writeln!(module, "-- Source SHA-256: {:x}", Sha256::digest(text)).unwrap();
    writeln!(module, "-- bigint = Int; {numeric_model}\n").unwrap();
    module.push_str(&printer.out);
    module
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Definition, Record};

    #[test]
    fn literals_do_not_request_imports_or_introduce_lean_syntax() {
        let text = "_root_.JS.Number\"\\\n\t\r\0\u{85}\u{202e}\u{2066}🚀";
        let model = Model {
            definitions: vec![Definition {
                name: "s".into(),
                params: None,
                value: Expr::new(Type::String, ExprKind::String(text.into())),
            }],
            ..Model::default()
        };
        let code = emit(&model, "", "Test", NumberMode::Js);
        assert!(!code.contains("import "));
        assert!(code.contains(r#""_root_.JS.Number\"\\\n\t\r\u0000\u0085\u202e\u2066🚀""#));
    }

    #[test]
    fn field_types_qualify_records_and_can_require_the_runtime() {
        let model = Model {
            records: vec![
                Record {
                    name: "A".into(),
                    fields: vec![("value".into(), Type::Number)],
                },
                Record {
                    name: "B".into(),
                    fields: vec![
                        ("A".into(), Type::Boolean),
                        (
                            "values".into(),
                            Type::List(Box::new(Type::Record("A".into()))),
                        ),
                    ],
                },
            ],
            ..Model::default()
        };
        let code = emit(&model, "", "Test", NumberMode::Js);
        assert!(code.starts_with("import Leaner.Runtime.Number\n\n"));
        assert!(code.contains("«values» : (List _root_.Test.«A»)"));
        let int_code = emit(&model, "", "Test", NumberMode::Int);
        assert!(int_code.contains("«value» : Int"));
        assert!(!int_code.contains("import "));
    }
}
