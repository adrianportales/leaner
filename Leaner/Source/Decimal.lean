import Leaner.Source.Operators

/-!
Decimal formatting of Number primitives, ECMA-262 2025 §§21.1.3.2–5.
An explicit digit count asks for the nearest decimal with that many
digits, with exact ties rounded away from zero. An omitted precision
uses Number::toString's shortest round-trip digits instead.
-/
namespace Leaner.Source.Decimal

open JS.Number

inductive Op where
  | toFixed | toExponential | toPrecision
  deriving Repr, DecidableEq

private def text (s : String) : Value :=
  .string (s.toList.map (fun c => c.toNat.toUInt16))

private def zeros (count : Nat) : String := String.mk (List.replicate count '0')

/-- Round a nonnegative ratio to an integer, taking the larger candidate
at a midpoint. The sign is applied after rounding the magnitude. -/
def nearest (n d : Nat) : Nat :=
  if 2 * (n % d) ≥ d then n / d + 1 else n / d

theorem nearest_tie (n d : Nat) (h : 2 * (n % d) = d) :
    nearest n d = n / d + 1 := by
  simp [nearest, h]

theorem nearest_bounds (n d : Nat) (h : d > 0) :
    2 * n < 2 * (d * nearest n d) + d ∧
    2 * (d * nearest n d) ≤ 2 * n + d := by
  have decomp : 2 * n = 2 * (d * (n / d)) + 2 * (n % d) := by
    rw [← Nat.mul_add, Nat.div_add_mod]
  rw [decomp]
  unfold nearest
  split
  · rename_i up
    rw [Nat.mul_succ, Nat.mul_add, Nat.two_mul d,
      Nat.add_assoc (2 * (d * (n / d))) (2 * (n % d))]
    constructor
    · apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
      apply Nat.add_lt_add_left
      rw [← Nat.two_mul]
      exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt n h) (by decide)
    · exact Nat.add_le_add_left (Nat.add_le_add_right up _) _
  · rename_i down
    exact ⟨Nat.add_lt_add_left (Nat.lt_of_not_ge down) _,
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)⟩

private def point (digits : String) (index : Nat) : String :=
  if index == digits.length then digits
  else digits.take index ++ "." ++ digits.drop index

private def scientific (digits : String) (exponent : Int) : String :=
  point digits 1 ++ (if exponent < 0 then "e-" else "e+") ++ toString exponent.natAbs

private def fixed (n count : Nat) : String :=
  let digits := toString (nearest (n * 10^count) scale)
  let padded := zeros (count + 1 - digits.length) ++ digits
  point padded (padded.length - count)

/-- Round n subnormal units to p significant digits. The exact order
of n / scale is found after scaling even the smallest subnormal above
one. A carry across a power of ten changes the exponent. -/
private def significant (n p : Nat) : String × Int :=
  if n = 0 then (zeros p, 0)
  else
    let order := NumberText.order 10 (n * 10^324 / scale)
    let exponent := (order : Int) - 324
    let shift := (p : Int) - 1 - exponent
    let coeff := nearest (n * 10^shift.toNat) (scale * 10^(-shift).toNat)
    if coeff ≥ 10^p then (toString (coeff / 10), exponent + 1)
    else (toString coeff, exponent)

private def exponential (m : Nat) (count : Option Nat) : String :=
  match count with
  | none =>
    if m = 0 then "0e+0"
    else
      let (coeff, e) := NumberText.digits m
      let digits := toString coeff
      scientific digits (e + digits.length - 1)
  | some f =>
    let (digits, e) := significant (units m) (f + 1)
    scientific digits e

private def precision (n count : Nat) : String :=
  let (digits, e) := significant n count
  if e < -6 ∨ e ≥ (count : Int) then scientific digits e
  else if e < 0 then "0." ++ zeros (e.natAbs - 1) ++ digits
  else point digits (e.toNat + 1)

/-- The caller evaluates arguments in order, filling missing digits with
undefined. Check the receiver before count conversion. For nonfinite
receivers, only toFixed checks the range of the converted count. -/
def apply (op : Op) (receiver first : Value) : Except Fault Value := do
  let .number x := receiver | throw .typeError
  if op == .toPrecision && first == .undefined then return .string receiver.text
  let .number arg ← unary .plus first | throw .typeError
  if !x.isFinite && op != .toFixed then return .string receiver.text
  if let .infinity _ := arg then throw .rangeError
  let count := arg.truncInt
  if count < (if op == .toPrecision then 1 else 0) || count > 100 then throw .rangeError
  let .finite neg m := x | return .string receiver.text
  let n := units m.val
  if op == .toFixed && n ≥ 10^21 * scale then return .string receiver.text
  let magnitude := match op with
    | .toFixed => fixed n count.toNat
    | .toExponential => exponential m.val (if first == .undefined then none else some count.toNat)
    | .toPrecision => precision n count.toNat
  return text ((if neg && m.val != 0 then "-" else "") ++ magnitude)

theorem precision_omitted (x : JS.Number) :
    apply .toPrecision (.number x) .undefined = .ok (.string (Value.number x).text) := rfl

theorem invalid_receiver (op : Op) (v a : Value) (h : ∀ x, v ≠ .number x) :
    apply op v a = .error .typeError := by
  cases v <;> first | rfl | exact absurd rfl (h _)

theorem bigint_count (op : Op) (x : JS.Number) (i : Int) :
    apply op (.number x) (.bigint i) = .error .typeError := by
  cases op <;> rfl

-- Exact ties round away from zero, while the binary64 nearest to
-- decimal 1.005 lies slightly below the two-place rounding boundary.
example : (apply .toFixed (.number (.ofBits 0xbff4000000000000)) (.number (.ofNat 1))).toOption =
    some (text "-1.3") := by decide +kernel
example : (apply .toFixed (.number (.ofBits 0x3ff0147ae147ae14)) (.number (.ofNat 2))).toOption =
    some (text "1.00") := by decide +kernel
example : (apply .toFixed (.number (.ofBits 0xbf50624dd2f1a9fc)) (.number (.ofNat 2))).toOption =
    some (text "-0.00") := by decide +kernel
example : (apply .toFixed (.number .negZero) (.number (.ofNat 3))).toOption =
    some (text "0.000") := by decide +kernel
example : (apply .toFixed (.number (.ofBits 0x444b1ae4d6e2ef50)) (.number (.ofNat 2))).toOption =
    some (text "1e+21") := by decide +kernel
example : (apply .toFixed (.number (.ofBits 0x43abc16d674ec801)) .undefined).toOption =
    some (text "1000000000000000128") := by decide +kernel

-- Exponent rollover, shortest notation, and the fixed-point boundary.
example : (apply .toExponential (.number (.ofBits 0x4023fae147ae147b)) (.number (.ofNat 1))).toOption =
    some (text "1.0e+1") := by decide +kernel
example : (apply .toExponential (.number (.ofBits 1)) .undefined).toOption =
    some (text "5e-324") := by decide +kernel
example : (apply .toPrecision (.number (.ofBits 0x3eb0c6f7a0b5ed8d)) (.number (.ofNat 3))).toOption =
    some (text "0.00000100") := by decide +kernel
example : (apply .toPrecision (.number (.ofBits 0x3e7ad7f29abcaf48)) (.number (.ofNat 3))).toOption =
    some (text "1.00e-7") := by decide +kernel

-- A nonfinite receiver still requires count coercion, but only toFixed
-- rejects an out-of-range count before returning the nonfinite spelling.
example : apply .toFixed (.number .nan) (.number .posInf) = .error .rangeError := rfl
example : apply .toExponential (.number .nan) (.number .posInf) = .ok (text "NaN") := rfl
example : apply .toPrecision (.number .negInf) (.number .zero) = .ok (text "-Infinity") := rfl
example : apply .toPrecision (.number .zero) (.number .zero) = .error .rangeError := rfl

end Leaner.Source.Decimal
