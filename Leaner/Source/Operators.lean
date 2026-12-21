import Leaner.Source.Value
import Leaner.Source.Math
import Leaner.Source.Precision
import Leaner.Source.Power
import Leaner.Source.Elementary
import Leaner.Source.Trig
import Leaner.Source.NumberText
import Leaner.Source.StringNumeric

/-! Operators on the primitive fragment. Operands cannot invoke user code. Operand evaluation belongs to the caller. -/
namespace Leaner.Source

inductive MathUnary where
  | abs | sign | trunc | ceil | floor | round | clz32 | fround | f16round | sqrt
  | exp | log | expm1 | log1p | log2 | log10 | cbrt | sinh | cosh | tanh | asinh | acosh | atanh
  | sin | cos | tan | asin | acos | atan
  deriving Repr, DecidableEq

def MathUnary.apply : MathUnary → JS.Number → JS.Number
  | .abs => Math.abs
  | .sign => Math.sign
  | .trunc => Math.trunc
  | .ceil => Math.ceil
  | .floor => Math.floor
  | .round => Math.round
  | .clz32 => Math.clz32
  | .fround => Precision.fround
  | .f16round => Precision.f16round
  | .sqrt => Precision.sqrt
  | .exp => Elementary.exp
  | .log => Elementary.log
  | .expm1 => Elementary.expm1
  | .log1p => Elementary.log1p
  | .log2 => Elementary.log2
  | .log10 => Elementary.log10
  | .cbrt => Elementary.cbrt
  | .sinh => Elementary.sinh
  | .cosh => Elementary.cosh
  | .tanh => Elementary.tanh
  | .asinh => Elementary.asinh
  | .acosh => Elementary.acosh
  | .atanh => Elementary.atanh
  | .sin => Trig.sin
  | .cos => Trig.cos
  | .tan => Trig.tan
  | .asin => Trig.asin
  | .acos => Trig.acos
  | .atan => Trig.atan

inductive MathBinary where
  | imul | min | max | pow | atan2
  deriving Repr, DecidableEq

def MathBinary.apply : MathBinary → JS.Number → JS.Number → JS.Number
  | .imul => Math.imul
  | .min => Math.min
  | .max => Math.max
  | .pow => Power.pow
  | .atan2 => Trig.atan2

inductive UnaryOp where
  | math (op : MathUnary)
  | numeric | plus | minus | bitNot | inc | dec | voidOp
  | length | index (i : Nat)
  | requireBase | requireString | fromCharCode | fromCodePoint
  | powZero | reciprocal | square
  | narrowBigInt (signed : Bool) (width : Nat)
  | typeOf | toString | number | bigint | boolean
  | isNaN | isFinite | isInteger | isSafeInteger
  deriving Repr, DecidableEq

inductive BinOp where
  | math (op : MathBinary)
  | add | sub | mul | div | rem | power | strictEq | eq | lt | le | gt | ge
  | bitAnd | bitOr | bitXor | shl | shr | ushr
  deriving Repr, DecidableEq

def Value.strictEq (l r : Value) : Bool :=
  match l, r with
  | .number x, .number y => x.strictEq y
  | _, _ => decide (l = r)

private inductive Numeric where
  | number (x : JS.Number)
  | bigint (i : Int)

private def toNumeric : Value → Numeric
  | .undefined => .number .nan
  | .null => .number .zero
  | .bool b => .number (if b then JS.Number.ofNat 1 else JS.Number.zero)
  | .bigint i => .bigint i
  | .number x => .number x
  | .string s => .number (StringNumeric.toNumber s)

/-- ECMA-262 §7.2.13 on primitive values without symbols.
Null and undefined form a distinct equivalence class. Compare mixed
numeric operands exactly, including fractional Numbers and both zeros. -/
def Value.looseEq (l r : Value) : Bool :=
  if l.nullish || r.nullish then l.nullish && r.nullish
  else
    match l, r with
    | .string x, .string y => decide (x = y)
    | .bigint i, .string s | .string s, .bigint i => StringNumeric.toBigInt s == some i
    | _, _ =>
      match toNumeric l, toNumeric r with
      | .number x, .number y => x.strictEq y
      | .bigint x, .bigint y => decide (x = y)
      | .number (.finite s m), .bigint i | .bigint i, .number (.finite s m) =>
        decide (JS.Number.signed s (JS.Number.units m.val) = i * (JS.Number.scale : Int))
      | _, _ => false

/-- All non-string primitives have ASCII spellings. -/
private def ascii (s : String) : List UInt16 := s.toList.map (fun c => c.toNat.toUInt16)

def Value.text : Value → List UInt16
  | .undefined => ascii "undefined"
  | .null => ascii "null"
  | .bool b => ascii (toString b)
  | .number x => ascii (NumberText.render x)
  | .bigint i => ascii (toString i)
  | .string s => s

def Value.typeName : Value → String
  | .undefined => "undefined"
  | .null => "object"
  | .bool _ => "boolean"
  | .number _ => "number"
  | .bigint _ => "bigint"
  | .string _ => "string"

private def asBigInt : Value → Except Fault Value
  | .string s =>
    match StringNumeric.toBigInt s with
    | some i => .ok (.bigint i)
    | none => .error .syntaxError
  | .bool b => .ok (.bigint (if b then 1 else 0))
  | .number n => if n.isInteger then .ok (.bigint n.truncInt) else .error .rangeError
  | .bigint i => .ok (.bigint i)
  | _ => .error .typeError

private def numberTest (p : JS.Number → Bool) : Value → Except Fault Value
  | .number n => .ok (.bool (p n))
  | _ => .ok (.bool false)

/-- BigInt.asIntN and BigInt.asUintN take ToBigInt, which rejects
Number inputs even when the Number denotes an integer. -/
def narrowBigInt (signed : Bool) (width : Nat) (x : Value) : Except Fault Value := do
  if let .number _ := x then throw .typeError
  let .bigint n ← asBigInt x | throw .typeError
  let modulus := (2 : Int) ^ width
  let low := n % modulus
  return .bigint (if signed && 2 * low ≥ modulus then low - modulus else low)

/-- The update operators compute the new value only. The surrounding
assignment writes it back when the old result is discarded. Unary plus
uses ToNumber, so applying it to a BigInt throws. -/
def unary (op : UnaryOp) (x : Value) : Except Fault Value :=
  match op, toNumeric x with
  | .math fn, .number n => .ok (.number (fn.apply n))
  | .math _, .bigint _ => .error .typeError
  | .narrowBigInt signed width, _ => narrowBigInt signed width x
  | .powZero, .number _ => .ok (.number (.ofNat 1))
  | .reciprocal, .number n => .ok (.number ((JS.Number.ofNat 1).div n))
  | .square, .number n => .ok (.number (n.mul n))
  | .powZero, .bigint _ | .reciprocal, .bigint _ | .square, .bigint _ => .error .typeError
  | .requireBase, _ => if x.nullish then .error .typeError else .ok x
  | .requireString, _ =>
    match x with
    | .string _ => .ok x
    | _ => .error .typeError
  | .fromCharCode, .number n => .ok (.string [n.toUint32.toUInt16])
  | .fromCodePoint, .number n =>
    let i := n.truncInt
    if !n.isInteger || i < 0 || i > 0x10ffff then .error .rangeError
    else if i < 0x10000 then .ok (.string [i.toNat.toUInt16])
    else
      let k := i.toNat - 0x10000
      .ok (.string [(0xd800 + k / 1024).toUInt16, (0xdc00 + k % 1024).toUInt16])
  | .fromCharCode, .bigint _ | .fromCodePoint, .bigint _ => .error .typeError
  | .length, _ =>
    match x with
    | .null | .undefined => .error .typeError
    | .string s => .ok (.number (.ofNat s.length))
    | _ => .ok .undefined
  | .index i, _ =>
    match x with
    | .null | .undefined => .error .typeError
    | .string s => .ok ((s[i]?.map (fun c => Value.string [c])).getD .undefined)
    | _ => .ok .undefined
  | .typeOf, _ => .ok (.string (ascii x.typeName))
  | .toString, _ => .ok (.string x.text)
  | .boolean, _ => .ok (.bool x.truthy)
  | .numeric, .bigint i => .ok (.bigint i)
  | .numeric, .number n | .number, .number n => .ok (.number n)
  | .number, .bigint i => .ok (.number (.ofInt i))
  | .bigint, _ => asBigInt x
  | .isNaN, _ => numberTest JS.Number.isNaN x
  | .isFinite, _ => numberTest JS.Number.isFinite x
  | .isInteger, _ => numberTest JS.Number.isInteger x
  | .isSafeInteger, _ => numberTest JS.Number.isSafeInteger x
  | .voidOp, _ => .ok .undefined
  | .plus, .number n => .ok (.number n)
  | .plus, .bigint _ => .error .typeError
  | .minus, .number n => .ok (.number n.neg)
  | .minus, .bigint i => .ok (.bigint (-i))
  | .bitNot, .number n => .ok (.number n.bitNot)
  | .bitNot, .bigint i => .ok (.bigint (~~~i))
  | .inc, .number n => .ok (.number (n.add (.ofNat 1)))
  | .inc, .bigint i => .ok (.bigint (i + 1))
  | .dec, .number n => .ok (.number (n.sub (.ofNat 1)))
  | .dec, .bigint i => .ok (.bigint (i - 1))

/-- The call evaluates the complete argument list before any coercion.
This includes arguments following NaN, infinity and invalid code points. -/
inductive Variadic where
  | min | max | hypot | fromCharCode | fromCodePoint | concat
  deriving Repr, DecidableEq

def Variadic.apply (op : Variadic) (args : List Value) : Except Fault Value := do
  match op with
  | .concat => return .string (args.flatMap Value.text)
  | .fromCharCode | .fromCodePoint =>
    let kind := if op = .fromCharCode then UnaryOp.fromCharCode else .fromCodePoint
    let chunks ← args.mapM fun v => do
      let .string s ← unary kind v | throw Fault.typeError
      return s
    return .string chunks.flatten
  | .min | .max | .hypot =>
    let xs ← args.mapM fun v => do
      let .number n ← unary .plus v | throw Fault.typeError
      return n
    if op = .hypot then return .number (Elementary.hypot xs)
    if op = .min then return .number (xs.foldl Math.min .posInf)
    return .number (xs.foldl Math.max .negInf)

/-- BigInt uses unbounded two's complement. The bits of `-x - 1` are
the complement of those of `x`. For mixed signs clear the bits of the
negative operand's complement wherever the positive operand is set. -/
def BigInt.bitOr : Int → Int → Int
  | .ofNat x, .ofNat y => .ofNat (x ||| y)
  | .negSucc x, .negSucc y => .negSucc (x &&& y)
  | .negSucc x, .ofNat y | .ofNat y, .negSucc x => .negSucc (x ^^^ (x &&& y))

def BigInt.bitAnd (x y : Int) : Int := ~~~(bitOr (~~~x) (~~~y))

def BigInt.bitXor : Int → Int → Int
  | .ofNat x, .ofNat y | .negSucc x, .negSucc y => .ofNat (x ^^^ y)
  | .negSucc x, .ofNat y | .ofNat x, .negSucc y => .negSucc (x ^^^ y)

/-- Negative counts reverse the direction. Arithmetic right shift uses
floor division, distinct from truncation in BigInt division. -/
def BigInt.shl (x y : Int) : Int :=
  if y < 0 then x >>> (-y).toNat
  else if x = 0 then 0 else x * 2 ^ y.toNat

def BigInt.shr (x y : Int) : Int := shl x (-y)

def BigInt.bit (i : Nat) : Int → Bool
  | .ofNat x => x.testBit i
  | .negSucc x => !x.testBit i

theorem BigInt.bit_bitOr (x y : Int) (i : Nat) :
    bit i (bitOr x y) = (bit i x || bit i y) := by
  cases x <;> cases y <;>
    simp only [bit, bitOr, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  all_goals
    rename_i a b
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem BigInt.bit_not (x : Int) (i : Nat) : bit i (~~~x) = !(bit i x) := by
  cases x <;> simp [bit, Int.not, Complement.complement]

theorem BigInt.bit_bitAnd (x y : Int) (i : Nat) :
    bit i (bitAnd x y) = (bit i x && bit i y) := by
  simp [bitAnd, bit_not, bit_bitOr]

theorem BigInt.bit_bitXor (x y : Int) (i : Nat) :
    bit i (bitXor x y) = (bit i x ^^ bit i y) := by
  cases x <;> cases y <;> simp only [bit, bitXor, Nat.testBit_xor]
  all_goals
    rename_i a b
    cases a.testBit i <;> cases b.testBit i <;> rfl

theorem BigInt.shl_exact (x y : Int) :
    shl x y = if y < 0 then x / (2 ^ (-y).toNat : Int) else x * 2 ^ y.toNat := by
  by_cases h : x = 0 <;> simp [shl, Int.shiftRight_eq_div_pow, Int.natCast_pow, h]

private def arithmetic (op : BigInt.Op) : Numeric → Numeric → Except Fault Value
  | .bigint x, .bigint y =>
    match BigInt.applyOp op x y with
    | .ok i => .ok (.bigint i)
    | .error () => .error .rangeError
  | .number x, .number y =>
    .ok (.number (match op with
      | .add => x.add y
      | .sub => x.sub y
      | .mul => x.mul y
      | .div => x.div y
      | .rem => x.rem y))
  | _, _ => .error .typeError

/-- IsLessThan on the numeric fragment. Preserve the unordered result
until the relational operator consumes it. For mixed finite operands
compare integer multiples of 2⁻¹⁰⁷⁴, avoiding conversion in either direction. -/
private def less : Numeric → Numeric → Option Bool
  | .number .nan, _ | _, .number .nan => none
  | .number x, .number y => some (x.lt y)
  | .bigint i, .bigint j => some (decide (i < j))
  | .number (.infinity s), .bigint _ => some s
  | .bigint _, .number (.infinity s) => some (!s)
  | .number (.finite s m), .bigint i =>
    some (decide (JS.Number.signed s (JS.Number.units m.val) < i * (JS.Number.scale : Int)))
  | .bigint i, .number (.finite s m) =>
    some (decide (i * (JS.Number.scale : Int) < JS.Number.signed s (JS.Number.units m.val)))

private def bitwise (num : JS.Number → JS.Number → JS.Number) (big : Int → Int → Int) :
    Numeric → Numeric → Except Fault Value
  | .number x, .number y => .ok (.number (num x y))
  | .bigint x, .bigint y => .ok (.bigint (big x y))
  | _, _ => .error .typeError

/-- Lexicographic order is by unsigned UTF-16 units. BigInt/String
comparisons parse an integer directly and may be unordered. -/
private def isLess : Value → Value → Option Bool
  | .string s, .string t => some (decide (s < t))
  | .bigint i, .string s => (StringNumeric.toBigInt s).map (fun j => decide (i < j))
  | .string s, .bigint i => (StringNumeric.toBigInt s).map (fun j => decide (j < i))
  | l, r => less (toNumeric l) (toNumeric r)

private def addValues (l r : Value) : Except Fault Value :=
  match l, r with
  | .string _, _ | _, .string _ => .ok (.string (l.text ++ r.text))
  | _, _ => arithmetic .add (toNumeric l) (toNumeric r)

def numericIndex (l r : Value) : Except Fault Value :=
  -- Numeric keys on primitive bases cannot resolve to inherited methods
  -- under the unmodified intrinsics assumption. -0 denotes property "0".
  if l.nullish then .error .typeError else
    match r with
    | .number n =>
      if n.isInteger && n.truncInt ≥ 0 then unary (.index n.truncInt.toNat) l
      else .ok .undefined
    | .bigint i => if i ≥ 0 then unary (.index i.toNat) l else .ok .undefined
    | _ => .error .typeError

def binary (op : BinOp) (l r : Value) : Except Fault Value :=
  match op with
  | .power =>
    match toNumeric l, toNumeric r with
    | .number x, .number y => .ok (.number (Power.pow x y))
    | .bigint x, .bigint y =>
      if y < 0 then .error .rangeError else .ok (.bigint (x ^ y.toNat))
    | _, _ => .error .typeError
  | .math fn =>
    match toNumeric l, toNumeric r with
    | .number x, .number y => .ok (.number (fn.apply x y))
    | _, _ => .error .typeError
  | .strictEq => .ok (.bool (l.strictEq r))
  | .eq => .ok (.bool (l.looseEq r))
  | .lt => .ok (.bool ((isLess l r) == some true))
  | .le => .ok (.bool ((isLess r l) == some false))
  | .gt => .ok (.bool ((isLess r l) == some true))
  | .ge => .ok (.bool ((isLess l r) == some false))
  | .add => addValues l r
  | .sub => arithmetic .sub (toNumeric l) (toNumeric r)
  | .mul => arithmetic .mul (toNumeric l) (toNumeric r)
  | .div => arithmetic .div (toNumeric l) (toNumeric r)
  | .rem => arithmetic .rem (toNumeric l) (toNumeric r)
  | .bitOr => bitwise JS.Number.bitOr BigInt.bitOr (toNumeric l) (toNumeric r)
  | .bitAnd => bitwise JS.Number.bitAnd BigInt.bitAnd (toNumeric l) (toNumeric r)
  | .bitXor => bitwise JS.Number.bitXor BigInt.bitXor (toNumeric l) (toNumeric r)
  | .shl => bitwise JS.Number.shl BigInt.shl (toNumeric l) (toNumeric r)
  | .shr => bitwise JS.Number.shr BigInt.shr (toNumeric l) (toNumeric r)
  | .ushr =>
    match toNumeric l, toNumeric r with
    | .number x, .number y => .ok (.number (x.ushr y))
    | _, _ => .error .typeError

theorem bitOr_zero (x : JS.Number) :
    binary .bitOr (.number x) (.number .zero) = .ok (.number (.ofInt x.toInt32)) := by
  let w := BitVec.ofInt 32 x.truncInt
  change Except.ok (ε := Fault) (Value.number (.ofInt (w ||| 0#32).toInt)) =
    .ok (.number (.ofInt w.toInt))
  rw [BitVec.or_zero]

theorem ushr_zero (x : JS.Number) :
    binary .ushr (.number x) (.number .zero) = .ok (.number (.ofNat x.toUint32)) := by
  let w := BitVec.ofInt 32 x.truncInt
  change Except.ok (ε := Fault) (Value.number (.ofNat (w >>> 0).toNat)) =
    .ok (.number (.ofNat w.toNat))
  rw [BitVec.ushiftRight_zero]

theorem bigint_ushr_throws (x y : Int) :
    binary .ushr (.bigint x) (.bigint y) = .error .typeError := rfl

theorem Value.strictEq_self (x : Value) : x.strictEq x = false ↔ x = .number .nan := by
  cases x with
  | number n => cases n <;> simp [strictEq, JS.Number.strictEq, JS.Number.sameValue, JS.Number.isNaN]
  | _ => simp [strictEq]

theorem Value.looseEq_null (x : Value) :
    x.looseEq .null = x.nullish ∧ x.looseEq .undefined = x.nullish := by
  cases x <;> exact ⟨rfl, rfl⟩

theorem mixed_eq_finite (s : Bool) (m : Fin 0x7ff0000000000000) (i : Int) :
    let n := Value.number (.finite s m)
    let same := JS.Number.signed s (JS.Number.units m.val) = i * (JS.Number.scale : Int)
    (binary .eq n (.bigint i) = .ok (.bool true) ↔ same) ∧
    (binary .eq (.bigint i) n = .ok (.bool true) ↔ same) := by
  simp [binary, Value.looseEq, Value.nullish, toNumeric]

theorem reverse_order (x y : Value) :
    binary .gt x y = binary .lt y x ∧ binary .ge x y = binary .le y x := ⟨rfl, rfl⟩

theorem mixed_arithmetic_throws (op : BinOp) (i : Int) (x : JS.Number)
    (hne : op ≠ .strictEq) (hlt : op ≠ .lt) (hle : op ≠ .le)
    (heq : op ≠ .eq) (hgt : op ≠ .gt) (hge : op ≠ .ge) :
    binary op (.bigint i) (.number x) = .error .typeError ∧
    binary op (.number x) (.bigint i) = .error .typeError := by
  cases op <;> first | contradiction | exact ⟨rfl, rfl⟩

/-- Mixed comparisons preserve the exact value even outside the safe integer range. -/
theorem mixed_compare_finite (s : Bool) (m : Fin 0x7ff0000000000000) (i : Int) :
    let n := Value.number (.finite s m)
    let x := JS.Number.signed s (JS.Number.units m.val)
    let y := i * (JS.Number.scale : Int)
    (binary .lt n (.bigint i) = .ok (.bool true) ↔ x < y) ∧
    (binary .le n (.bigint i) = .ok (.bool true) ↔ x ≤ y) ∧
    (binary .lt (.bigint i) n = .ok (.bool true) ↔ y < x) ∧
    (binary .le (.bigint i) n = .ok (.bool true) ↔ y ≤ x) := by
  simp [binary, isLess, toNumeric, less]

/-- The runtime's mixed ordering agrees with IsLessThan in either direction,
including the unordered case consumed by the non-strict operators. -/
theorem mixed_order_agrees (x : JS.Number) (i : Int) :
    binary .lt (.number x) (.bigint i) = .ok (.bool (x.ltInt i)) ∧
    binary .le (.number x) (.bigint i) = .ok (.bool (x.leInt i)) ∧
    binary .lt (.bigint i) (.number x) = .ok (.bool (x.gtInt i)) ∧
    binary .le (.bigint i) (.number x) = .ok (.bool (x.geInt i)) := by
  cases x with
  | nan => exact ⟨rfl, rfl, rfl, rfl⟩
  | infinity s => cases s <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | finite s m =>
    let a := JS.Number.signed s (JS.Number.units m.val)
    let b := i * (JS.Number.scale : Int)
    change binary .lt _ _ = .ok (.bool (decide (a < b))) ∧
      binary .le _ _ = .ok (.bool (decide (a ≤ b))) ∧
      binary .lt _ _ = .ok (.bool (decide (b < a))) ∧
      binary .le _ _ = .ok (.bool (decide (b ≤ a)))
    simp [binary, isLess, toNumeric, less, a, b]
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp

-- 2⁵³ and 2⁵³ + 1 would coincide if both were rounded to Number.
example : binary .lt (.number (JS.Number.ofInt 9007199254740992))
    (.bigint 9007199254740993) = .ok (.bool true) := by rfl
example : binary .le (.number (JS.Number.ofBits 0x3fe0000000000000))
    (.bigint 0) = .ok (.bool false) := by rfl
example : binary .le (.bigint 0) (.number .nan) = .ok (.bool false) := by rfl
example : binary .lt (.number JS.Number.negInf) (.bigint (-1)) = .ok (.bool true) := by rfl
example : binary .strictEq (.number JS.Number.negZero) (.number JS.Number.zero) =
    .ok (.bool true) := by rfl
example : binary .strictEq (.bool false) (.bigint 0) = .ok (.bool false) := by rfl
example : binary .div (.bool true) (.bool false) = .ok (.number JS.Number.posInf) := by rfl
example : binary .div (.bigint 1) (.bigint 0) = .error .rangeError := by rfl
example : binary .add .undefined (.number JS.Number.zero) = .ok (.number .nan) := by rfl

example : binary .eq .null .undefined = .ok (.bool true) := rfl
example : binary .strictEq .null .undefined = .ok (.bool false) := rfl
example : binary .eq .null (.number .zero) = .ok (.bool false) := rfl
example : binary .ge .null (.number .zero) = .ok (.bool true) := rfl
example : binary .ge .undefined .null = .ok (.bool false) := rfl
example : binary .eq (.bool true) (.bigint 1) = .ok (.bool true) := rfl
example : binary .eq (.bigint 0) (.number .negZero) = .ok (.bool true) := rfl
example : binary .eq (.bigint 9007199254740993) (.number (.ofInt 9007199254740992)) =
    .ok (.bool false) := rfl
example : unary .plus (.bigint 1) = .error .typeError := rfl
example : unary .minus .null = .ok (.number .negZero) := rfl
example : unary .inc (.bool true) = .ok (.number (.ofNat 2)) := rfl
example : unary .dec (.bigint 0) = .ok (.bigint (-1)) := rfl
example : unary .bitNot (.bigint 0) = .ok (.bigint (-1)) := rfl
example : binary .shr (.bigint (-3)) (.bigint 1) = .ok (.bigint (-2)) := rfl
example : binary .shl (.bigint 3) (.bigint (-1)) = .ok (.bigint 1) := rfl
example : binary .shl (.number (.ofNat 1)) (.number (.ofNat 33)) =
    .ok (.number (.ofNat 2)) := rfl
example : binary .bitXor (.bigint (-3)) (.bigint 1) = .ok (.bigint (-4)) := rfl
example : binary .bitAnd (.bigint (-3)) (.bigint 1) = .ok (.bigint 1) := rfl

-- OR and unsigned shift use numeric coercion on each operand.
example : binary .bitOr (.bool true) .undefined = .ok (.number (.ofInt 1)) := by rfl
example : binary .ushr (.number (.ofInt (-1))) .undefined =
    .ok (.number (.ofNat 4294967295)) := by rfl
example : binary .ushr (.number (.ofInt (-1))) (.number (.ofInt 33)) =
    .ok (.number (.ofNat 2147483647)) := by rfl
example : binary .bitOr (.bigint (-2)) (.bool true) = .error .typeError := by rfl
example : binary .bitOr (.bigint (-2)) (.bigint 5) = .ok (.bigint (-1)) := by rfl
example : binary .bitOr (.bigint (2^80)) (.bigint 1) = .ok (.bigint (2^80 + 1)) := by rfl

theorem string_concat (s : List UInt16) (v : Value) :
    binary .add (.string s) v = .ok (.string (s ++ v.text)) := by cases v <;> rfl

theorem bigint_string_eq (x : Int) (s : List UInt16) :
    (.bigint x : Value).looseEq (.string s) = (StringNumeric.toBigInt s == some x) := rfl

example : binary .lt (.string [0xd800, 0xdc00]) (.string [0xe000]) = .ok (.bool true) := rfl
example : binary .le (.string [49, 46, 53]) (.bigint 2) = .ok (.bool false) := rfl
example : unary (.index 1) (.string [0xd800, 0xdc00]) = .ok (.string [0xdc00]) := rfl
example : unary .bigint (.string [45, 48, 120, 49]) = .error .syntaxError := rfl
example : unary .plus (.string [45, 48]) = .ok (.number .negZero) := rfl

end Leaner.Source
