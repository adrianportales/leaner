//! TypeScript resolves symbols. Check operand and contextual types against
//! the selected numeric model before constructing typed terms.
use crate::ast::Node;
use crate::ir::{
    BinaryOp, Binding, Expr, ExprKind, NumberBinaryOp, NumberMode, NumberUnaryOp, Type, UnaryOp,
};
use crate::module::Module;
use crate::names::LocalNames;
use crate::types::{check_list_depth, expect};
use crate::{Result, numbers};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Local {
    pub binding: Binding,
    pub mutable: bool,
}

pub(crate) struct Body<'m, 'a> {
    pub module: &'m mut Module<'a>,
    pub requires: usize,
    pub names: LocalNames,
    pub locals: HashMap<u32, Local>,
    pub returns: Option<Type>,
    pub loop_depth: usize,
    pub steps: usize,
}

impl<'m, 'a> Body<'m, 'a> {
    pub fn new(module: &'m mut Module<'a>) -> Self {
        Self {
            module,
            requires: 0,
            names: LocalNames::default(),
            locals: HashMap::new(),
            returns: None,
            loop_depth: 0,
            steps: 0,
        }
    }

    fn js(&self) -> bool {
        self.module.types.numbers == NumberMode::Js
    }

    fn reference(&mut self, id: Node<'a>) -> Result<Expr> {
        if let Some(local) = self.locals.get(&id.symbol()?) {
            return Ok(Expr::variable(&local.binding));
        }
        if self.js() {
            match id.library() {
                Some("NaN") => return Ok(numbers::binary64(f64::NAN)),
                Some("Infinity") => return Ok(numbers::binary64(f64::INFINITY)),
                _ => {}
            }
        }
        let def = self.module.resolve(id, &mut self.requires)?;
        if def.params.is_some() {
            return Err(id.unsupported("Functions cannot be passed around as values."));
        }
        Ok(Expr::new(
            def.value.ty.clone(),
            ExprKind::Var(def.name.clone()),
        ))
    }

    pub fn expression(&mut self, node: Node<'a>, expected: Option<&Type>) -> Result<Expr> {
        let value = match node.kind() {
            "ParenthesizedExpression" => return self.expression(node.get("expression"), expected),
            "Identifier" => self.reference(node)?,
            "TrueKeyword" | "FalseKeyword" => {
                Expr::new(Type::Boolean, ExprKind::Bool(node.kind() == "TrueKeyword"))
            }
            "BigIntLiteral" | "NumericLiteral" => {
                if node.kind() == "NumericLiteral" {
                    self.module.types.number(node)?;
                }
                numbers::literal(node, self.module.types.numbers)?
            }
            "StringLiteral" | "NoSubstitutionTemplateLiteral" => {
                if node.invalid_unicode() {
                    return Err(node.reject(
                        "L204",
                        "Lone UTF-16 surrogates have no Lean String representation.",
                    ));
                }
                Expr::new(Type::String, ExprKind::String(node.text().into()))
            }
            "PrefixUnaryExpression" => self.unary(node)?,
            "BinaryExpression" => {
                let left = self.expression(node.get("left"), None)?;
                let token = node.get("operatorToken");
                let relational = matches!(token.text(), "<" | "<=" | ">" | ">=");
                let expected =
                    if self.js() && relational && matches!(left.ty, Type::Number | Type::BigInt) {
                        None
                    } else {
                        Some(&left.ty)
                    };
                let right = self.expression(node.get("right"), expected)?;
                self.binary(token, token.text(), left, right)?
            }
            "ConditionalExpression" => {
                let condition = self.expression(node.get("condition"), Some(&Type::Boolean))?;
                let yes = self.expression(node.get("whenTrue"), expected)?;
                let no = self.expression(node.get("whenFalse"), Some(&yes.ty))?;
                Expr::conditional(condition, yes, no)
            }
            "CallExpression" if !node.has("questionDotToken") && !node.has("typeArguments") => {
                self.call(node)?
            }
            "PropertyAccessExpression" if !node.has("questionDotToken") => self.projection(node)?,
            "ObjectLiteralExpression" => self.record(node, expected)?,
            "ArrayLiteralExpression" => self.array(node, expected)?,
            _ => return Err(node.unexpected()),
        };
        expect(node, &value.ty, expected)?;
        Ok(value)
    }

    fn call(&mut self, node: Node<'a>) -> Result<Expr> {
        let callee = node.get("expression");
        let args = node.list("arguments");
        if self.js() && callee.kind() == "PropertyAccessExpression" {
            let base = callee.get("expression");
            if callee.has("questionDotToken") || base.kind() != "Identifier" {
                return Err(callee.unexpected());
            }
            let name = callee.get("name").identifier()?;
            let kind = match (base.library(), name, args.as_slice()) {
                (Some("Object"), "is", [a, b]) => ExprKind::NumberBinary(
                    NumberBinaryOp::SameValue,
                    self.expression(*a, Some(&Type::Number))?.into(),
                    self.expression(*b, Some(&Type::Number))?.into(),
                ),
                (Some("Number"), name, [arg]) => {
                    let op = match name {
                        "isNaN" => NumberUnaryOp::IsNaN,
                        "isFinite" => NumberUnaryOp::IsFinite,
                        "isInteger" => NumberUnaryOp::IsInteger,
                        "isSafeInteger" => NumberUnaryOp::IsSafeInteger,
                        _ => {
                            return Err(
                                callee.unsupported("Expected a supported Number predicate.")
                            );
                        }
                    };
                    ExprKind::NumberUnary(op, self.expression(*arg, Some(&Type::Number))?.into())
                }
                _ => return Err(callee.unsupported(
                    "Expected a supported Number predicate or Object.is with numeric arguments.",
                )),
            };
            return Ok(Expr::new(Type::Boolean, kind));
        }

        callee.identifier()?;
        let def = self.module.resolve(callee, &mut self.requires)?;
        let params = def
            .params
            .as_ref()
            .filter(|p| p.len() == args.len())
            .ok_or_else(|| {
                node.unsupported("Expected a direct call with exactly one argument per parameter.")
            })?;
        let name = def.name.clone();
        let ty = def.value.ty.clone();
        let param_types: Vec<_> = params.iter().map(|p| p.ty.clone()).collect();
        let values = args
            .into_iter()
            .zip(&param_types)
            .map(|(arg, ty)| self.expression(arg, Some(ty)))
            .collect::<Result<_>>()?;
        Ok(Expr::new(ty, ExprKind::Call(name, values)))
    }

    fn projection(&mut self, node: Node<'a>) -> Result<Expr> {
        let base = node.get("expression");
        let id = node.get("name");
        let field = id.identifier()?;
        if base.kind() == "Identifier" {
            if let Some(value) = self.module.enum_values.get(&id.symbol()?) {
                return Ok(numbers::binary64(*value));
            }
            if self.js() && base.library() == Some("Number") {
                return numbers::constant(node, field);
            }
        }
        let value = self.expression(base, None)?;
        match &value.ty {
            Type::List(_) if field == "length" => {
                let ty = self.module.types.number(node)?;
                return Ok(Expr::new(ty, ExprKind::Length(value.into())));
            }
            Type::Record(name) => {
                if let Some(ty) = self.module.types.field(name, field) {
                    return Ok(Expr::new(
                        ty.clone(),
                        ExprKind::Get(value.into(), field.into()),
                    ));
                }
            }
            _ => {}
        }
        Err(node.unsupported("Only named record fields and array length are supported."))
    }

    fn record(&mut self, node: Node<'a>, expected: Option<&Type>) -> Result<Expr> {
        let Some(Type::Record(name)) = expected else {
            return Err(node.unsupported(
                "An object literal requires a named record type annotation or context.",
            ));
        };
        let mut fields = Vec::new();
        let mut seen = HashSet::new();
        for prop in node.list("properties") {
            if !matches!(
                prop.kind(),
                "PropertyAssignment" | "ShorthandPropertyAssignment"
            ) || prop.has("objectAssignmentInitializer")
            {
                return Err(prop
                    .unsupported("Only explicit data fields and shorthand fields are supported."));
            }
            let id = prop.get("name");
            let key = id.identifier()?;
            let ty = self
                .module
                .types
                .field(name, key)
                .filter(|_| seen.insert(key))
                .cloned()
                .ok_or_else(|| prop.unsupported("Unknown or duplicate field."))?;
            let expr = prop.child("initializer").unwrap_or(id);
            fields.push((key.into(), self.expression(expr, Some(&ty))?));
        }
        if fields.len() != self.module.types.field_count(name) {
            return Err(node.unsupported("Every record field must be initialized."));
        }
        Ok(Expr::new(
            Type::Record(name.clone()),
            ExprKind::Record(fields),
        ))
    }

    fn array(&mut self, node: Node<'a>, expected: Option<&Type>) -> Result<Expr> {
        let mut element = match expected {
            Some(Type::List(ty)) => Some(ty.clone()),
            _ => None,
        };
        let mut items = Vec::new();
        for item in node.list("elements") {
            let value = self.expression(item, element.as_deref())?;
            element.get_or_insert_with(|| Box::new(value.ty.clone()));
            items.push(value);
        }
        let ty = element
            .ok_or_else(|| node.unsupported("An empty array requires an explicit element type."))?;
        check_list_depth(node, &ty, 1)?;
        Ok(Expr::new(Type::List(ty), ExprKind::List(items)))
    }

    fn unary(&mut self, node: Node<'a>) -> Result<Expr> {
        let value = self.expression(node.get("operand"), None)?;
        let ty = value.ty.clone();
        let kind = match (node.operator(), &ty) {
            ("+", Type::Number) if self.js() => return Ok(value),
            ("-", Type::Number) if self.js() => {
                ExprKind::NumberUnary(NumberUnaryOp::Neg, value.into())
            }
            ("~", Type::Number) if self.js() => {
                ExprKind::NumberUnary(NumberUnaryOp::BitNot, value.into())
            }
            ("-", Type::Number | Type::BigInt) => ExprKind::Unary(UnaryOp::Neg, value.into()),
            ("!", Type::Boolean) => ExprKind::Unary(UnaryOp::Not, value.into()),
            _ => return Err(node.unsupported("Expected numeric negation or boolean not.")),
        };
        Ok(Expr::new(ty, kind))
    }

    pub fn binary(&self, node: Node<'a>, token: &str, left: Expr, right: Expr) -> Result<Expr> {
        if self.js()
            && matches!(
                (&left.ty, &right.ty),
                (Type::Number, Type::BigInt) | (Type::BigInt, Type::Number)
            )
        {
            return numbers::mixed_order(node, token, left, right);
        }
        expect(node, &right.ty, Some(&left.ty))?;
        if left.ty == Type::Number && self.js() {
            return numbers::binary(node, token, left, right);
        }
        let numeric = matches!(left.ty, Type::BigInt | Type::Number);
        let scalar = numeric || matches!(left.ty, Type::String | Type::Boolean);
        let (op, ty) = match token {
            "+" if numeric => (BinaryOp::Add, left.ty.clone()),
            "-" if numeric => (BinaryOp::Sub, left.ty.clone()),
            "*" if numeric => (BinaryOp::Mul, left.ty.clone()),
            "/" | "%" if left.ty == Type::BigInt => {
                // The pure result type cannot represent a RangeError.
                let magnitude = match &right.kind {
                    ExprKind::Unary(UnaryOp::Neg, x) => &x.kind,
                    kind => kind,
                };
                if !matches!(magnitude, ExprKind::Int(n) if n != "0") {
                    return Err(node.unsupported(
                        "BigInt division and remainder require a nonzero literal divisor.",
                    ));
                }
                (
                    if token == "/" {
                        BinaryOp::BigIntDiv
                    } else {
                        BinaryOp::BigIntRem
                    },
                    Type::BigInt,
                )
            }
            "**" if left.ty == Type::BigInt => {
                if !matches!(right.kind, ExprKind::Int(_)) {
                    return Err(node.unsupported(
                        "BigInt exponentiation requires an unsigned literal exponent.",
                    ));
                }
                (BinaryOp::BigIntPow, Type::BigInt)
            }
            "+" if left.ty == Type::String => (BinaryOp::Concat, Type::String),
            "<" if numeric => (BinaryOp::Lt, Type::Boolean),
            "<=" if numeric => (BinaryOp::Le, Type::Boolean),
            ">" if numeric => (BinaryOp::Gt, Type::Boolean),
            ">=" if numeric => (BinaryOp::Ge, Type::Boolean),
            "===" if scalar => (BinaryOp::Eq, Type::Boolean),
            "!==" if scalar => (BinaryOp::Ne, Type::Boolean),
            "&&" if left.ty == Type::Boolean => (BinaryOp::And, Type::Boolean),
            "||" if left.ty == Type::Boolean => (BinaryOp::Or, Type::Boolean),
            _ => {
                return Err(node.unsupported(format!(
                    "Operator {token} has no supported translation for these operands."
                )));
            }
        };
        Ok(Expr::new(
            ty,
            ExprKind::Binary(op, left.into(), right.into()),
        ))
    }
}
