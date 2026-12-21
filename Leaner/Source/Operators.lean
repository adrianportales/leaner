import Leaner.Source.Value

/-! Binary operators on the primitive fragment. No operand can invoke user
code or select string concatenation. Operand evaluation belongs to the caller. -/
namespace Leaner.Source

inductive BinOp where
  | add | sub | mul | div | rem | strictEq | lt | le | bitOr | ushr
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
  | .bool b => .number (if b then JS.Number.ofNat 1 else JS.Number.zero)
  | .bigint i => .bigint i
  | .number x => .number x

/-- BigInt uses unbounded two's complement. The bits of `-x - 1` are
the complement of those of `x`. For mixed signs clear the bits of the
negative operand's complement wherever the positive operand is set. -/
def BigInt.bitOr : Int → Int → Int
  | .ofNat x, .ofNat y => .ofNat (x ||| y)
  | .negSucc x, .negSucc y => .negSucc (x &&& y)
  | .negSucc x, .ofNat y | .ofNat y, .negSucc x => .negSucc (x ^^^ (x &&& y))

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

def binary (op : BinOp) (l r : Value) : Except Fault Value :=
  match op with
  | .strictEq => .ok (.bool (l.strictEq r))
  | .lt => .ok (.bool ((less (toNumeric l) (toNumeric r)) == some true))
  | .le => .ok (.bool ((less (toNumeric r) (toNumeric l)) == some false))
  | .add => arithmetic .add (toNumeric l) (toNumeric r)
  | .sub => arithmetic .sub (toNumeric l) (toNumeric r)
  | .mul => arithmetic .mul (toNumeric l) (toNumeric r)
  | .div => arithmetic .div (toNumeric l) (toNumeric r)
  | .rem => arithmetic .rem (toNumeric l) (toNumeric r)
  | .bitOr =>
    match toNumeric l, toNumeric r with
    | .number x, .number y => .ok (.number (x.bitOr y))
    | .bigint x, .bigint y => .ok (.bigint (BigInt.bitOr x y))
    | _, _ => .error .typeError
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

theorem mixed_arithmetic_throws (op : BinOp) (i : Int) (x : JS.Number)
    (hne : op ≠ .strictEq) (hlt : op ≠ .lt) (hle : op ≠ .le) :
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
  simp [binary, toNumeric, less]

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
    simp [binary, toNumeric, less, a, b]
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

-- OR and unsigned shift use numeric coercion on each operand.
example : binary .bitOr (.bool true) .undefined = .ok (.number (.ofInt 1)) := by rfl
example : binary .ushr (.number (.ofInt (-1))) .undefined =
    .ok (.number (.ofNat 4294967295)) := by rfl
example : binary .ushr (.number (.ofInt (-1))) (.number (.ofInt 33)) =
    .ok (.number (.ofNat 2147483647)) := by rfl
example : binary .bitOr (.bigint (-2)) (.bool true) = .error .typeError := by rfl
example : binary .bitOr (.bigint (-2)) (.bigint 5) = .ok (.bigint (-1)) := by rfl
example : binary .bitOr (.bigint (2^80)) (.bigint 1) = .ok (.bigint (2^80 + 1)) := by rfl

end Leaner.Source
