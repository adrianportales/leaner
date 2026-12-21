//! Literal conversion, built-in constants, and the closed set of binary64 operations.
use crate::Result;
use crate::ast::Node;
use crate::ir::{Expr, ExprKind, NumberBinaryOp as Op, NumberMode, Type, UnaryOp};
use std::fmt::Write;

const MAX_SAFE: u64 = (1 << 53) - 1;

pub(crate) fn binary64(value: f64) -> Expr {
    let bits = if value.is_nan() {
        0x7ff8_0000_0000_0000
    } else {
        value.to_bits()
    };
    Expr::new(Type::Number, ExprKind::Binary64(bits))
}

pub(crate) fn constant(node: Node<'_>, name: &str) -> Result<Expr> {
    let value = match name {
        "NaN" => f64::NAN,
        "POSITIVE_INFINITY" => f64::INFINITY,
        "NEGATIVE_INFINITY" => f64::NEG_INFINITY,
        "EPSILON" => f64::EPSILON,
        "MAX_VALUE" => f64::MAX,
        "MIN_VALUE" => f64::from_bits(1),
        "MAX_SAFE_INTEGER" => MAX_SAFE as f64,
        "MIN_SAFE_INTEGER" => -(MAX_SAFE as f64),
        _ => return Err(node.unsupported("Expected a supported Number constant.")),
    };
    Ok(binary64(value))
}

// Convert a checked integer token to decimal without first rounding to a
// machine integer. Non-decimal bigints can exceed both u128 and binary64.
fn decimal(raw: &str) -> String {
    let base = match raw.as_bytes() {
        [b'0', b'x' | b'X', ..] => 16,
        [b'0', b'b' | b'B', ..] => 2,
        [b'0', b'o' | b'O', ..] => 8,
        _ => return raw.to_owned(),
    };
    const RADIX: u32 = 100_000_000;
    let mut words = vec![0u32];
    for digit in raw[2..].chars() {
        let mut carry = digit.to_digit(base).expect("checked integer digit");
        for word in &mut words {
            let n = *word * base + carry;
            *word = n % RADIX;
            carry = n / RADIX;
        }
        if carry != 0 {
            words.push(carry);
        }
    }
    let mut result = words.pop().unwrap().to_string();
    for word in words.iter().rev() {
        write!(result, "{word:08}").unwrap();
    }
    result
}

pub(crate) fn literal(node: Node<'_>, mode: NumberMode) -> Result<Expr> {
    let raw = node.text().replace('_', "");
    if let Some(digits) = raw.strip_suffix('n') {
        return Ok(Expr::new(Type::BigInt, ExprKind::Int(decimal(digits))));
    }
    let digits = decimal(&raw);
    if mode == NumberMode::Js {
        let value = digits
            .parse()
            .map_err(|_| node.unsupported("Invalid numeric literal."))?;
        return Ok(binary64(value));
    }
    // Checking the spelling matters here. 1e-1000 rounds to zero but is not
    // a permitted integer literal.
    if !digits.parse::<u64>().is_ok_and(|n| n <= MAX_SAFE) {
        return Err(node.reject(
            "L203",
            "Only safe integer literals without decimal points or exponents are supported.",
        ));
    }
    Ok(Expr::new(Type::Number, ExprKind::Int(digits)))
}

// Normalize pure operands to Number first without rounding the BigInt.
pub(crate) fn mixed_order(node: Node<'_>, token: &str, left: Expr, right: Expr) -> Result<Expr> {
    let swap = left.ty == Type::BigInt;
    let op = match (token, swap) {
        ("<", false) | (">", true) => Op::LtInt,
        ("<=", false) | (">=", true) => Op::LeInt,
        (">", false) | ("<", true) => Op::GtInt,
        (">=", false) | ("<=", true) => Op::GeInt,
        _ => return Err(node.unsupported("Only relational comparisons may mix number and bigint.")),
    };
    let (n, i) = if swap { (right, left) } else { (left, right) };
    Ok(Expr::new(
        Type::Boolean,
        ExprKind::NumberBinary(op, n.into(), i.into()),
    ))
}

pub(crate) fn binary(node: Node<'_>, token: &str, left: Expr, right: Expr) -> Result<Expr> {
    let (op, ty) = match token {
        "+" => (Op::Add, Type::Number),
        "-" => (Op::Sub, Type::Number),
        "*" => (Op::Mul, Type::Number),
        "/" => (Op::Div, Type::Number),
        "%" => (Op::Rem, Type::Number),
        "&" => (Op::BitAnd, Type::Number),
        "|" => (Op::BitOr, Type::Number),
        "^" => (Op::BitXor, Type::Number),
        "<<" => (Op::Shl, Type::Number),
        ">>" => (Op::Shr, Type::Number),
        ">>>" => (Op::Ushr, Type::Number),
        "<" => (Op::Lt, Type::Boolean),
        "<=" => (Op::Le, Type::Boolean),
        ">" => (Op::Gt, Type::Boolean),
        ">=" => (Op::Ge, Type::Boolean),
        "===" | "!==" => (Op::StrictEq, Type::Boolean),
        _ => {
            return Err(node.unsupported(format!(
                "Operator {token} is unsupported for JavaScript numbers."
            )));
        }
    };
    let result = Expr::new(ty, ExprKind::NumberBinary(op, left.into(), right.into()));
    if token == "!==" {
        Ok(Expr::new(
            Type::Boolean,
            ExprKind::Unary(UnaryOp::Not, result.into()),
        ))
    } else {
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nondecimal_literals_can_exceed_machine_precision() {
        assert_eq!(
            decimal("0x100000000000000000000000000000000"),
            "340282366920938463463374607431768211456"
        );
        assert_eq!(decimal("0b01011"), "11");
        assert_eq!(decimal("0o000"), "0");
        assert_eq!(
            decimal("0x20000000000003")
                .parse::<f64>()
                .unwrap()
                .to_bits(),
            0x4340_0000_0000_0002
        );
    }
}
