import Leaner.Runtime.Number

/-!
ECMA-262 2025 §§6.1.6.1.3 and 21.3.2.27, after numeric coercion.
The final finite case is implementation-approximated. This implementation
uses integer arithmetic, with a single exact ratio for small integer powers.
It does not assume that every engine rounds an approximate power identically.
-/
namespace Leaner.Source.Power

open JS.Number

private def limit (negative grows : Bool) : JS.Number :=
  if grows then .infinity negative else .finite negative 0

/-- Remove only trailing zero bits of the binary64 significand before
raising the numerator and denominator to a bounded integer power. The
reciprocal is formed before rounding, including across the normal range. -/
private def integral (negative inverse : Bool) (x top n : Nat) : JS.Number :=
  let shift := min (top - 52) 1074
  let a := (x >>> shift) ^ n
  let b := pow2 ((1074 - shift) * n)
  match inverse with
  | true => roundUnits negative (b * scale) a
  | false => roundUnits negative (a * scale) b

namespace Fixed

/-- Fixed-point arithmetic shared with the elementary Math functions.
All series values are in units of 2⁻²⁵⁶. -/
def unit := pow2 256

private def logSeries (w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => logSeries w i (unit / (2 * i + 1) + w * acc / unit)

/-- For 1 ≤ a/b ≤ 2 put z = (a-b)/(a+b). Evaluate
ln(a/b) = 2z (1 + z²/3 + z⁴/5 + …) with 82 terms in Horner order.
With z ≤ 1/3, the omitted tail is below one fixed-point unit. Truncating
z and z² costs <1 and <2 units respectively. Each series suffix is at
most 9/8, so the two divisions per step contribute, with the z² error,
at most (2 + 2·9/8)·9/8 < 5 units overall. Including the last multiply
and divide gives a conservative absolute error below 16 units. -/
private def logMantissa (a b : Nat) : Nat :=
  let z := (a - b) * unit / (a + b)
  if z = 0 then 0 else
    2 * z * logSeries (z * z / unit) 82 0 / unit

def ln2 : Nat := 0xb17217f7d1cf79abc9e3b39803f2f6af40f343267298b62d8a0d175b8baafa2a

-- Checked cache of the common endpoint, using exactly the same series.
example : logMantissa 2 1 = ln2 := by decide +kernel

/-- |ln(x/scale)| with x positive and top = floor(log₂(x)). -/
def logMagnitude (x top : Nat) : Nat :=
  let mantissa := logMantissa x (pow2 top)
  if top < 1074 then (1074 - top) * ln2 - mantissa
  else (top - 1074) * ln2 + mantissa

private def expSeries (r : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => expSeries r i (unit + r * acc / ((i + 1) * unit))

/-- exp(r) on [0, ln 2] through degree 56. The tail is at most
2·0.7^57/57! < 2⁻²⁵⁶ and the propagated division errors are bounded by
exp(0.7) fixed-point units. -/
def expRemainder (r : Nat) : Nat :=
  if r = 0 then unit else expSeries r 56 unit

end Fixed

open Fixed

/-- For X = x/scale and Y = y/scale compute |Y ln X| = k ln 2 + r.
Keep k separate when rounding to avoid intermediate overflow and
premature rounding to zero.

The following analytic error estimate is outside the Lean proofs. X has
binary exponent in [-1074, 1023]. The log costs <1075·16 fixed-point units.
Here Y < 2^64 and for non-saturated output k ≤ 1075. Including reduction
by k·ln 2, the error in the reduced exponent is <2⁻¹⁷⁷. Exponentiating and
taking the optional reciprocal leave <2⁻¹⁷⁴ absolute error on the normalized
factor. Round that factor to a 160-bit fractional grid before binary64
rounding. This preserves exact halfway cases, including underflow ties.
Values extremely close to a tie may still round to the adjacent number. -/
private def approximate (negative grows : Bool) (x top y : Nat) : JS.Number :=
  let product := logMagnitude x top * y / scale
  let k := product / ln2
  if k ≥ 1076 then limit negative grows else
    let e := expRemainder (product % ln2)
    let factor := if grows then e else unit * unit / e
    let f := roundEven factor (pow2 96)
    if grows then roundUnits negative (f <<< (1074 + k)) (pow2 160)
    else roundUnits negative (f * scale) (pow2 (160 + k))

/-- Positive finite magnitudes X = x/scale and Y = y/scale, with X ≠ 1.
Every such binary64 base has |ln X| > 2⁻⁵⁴, even adjacent to 1.
For Y ≥ 2^64 this already exceeds 1075·ln 2 after multiplication.
The binade also gives a cheap lower bound on |log₂ X|. Saturating
early bounds all subsequent shifts and integer powers. -/
private def magnitude (negative inverse : Bool) (x y : Nat) : JS.Number :=
  let top := topBit 12 x
  let grows := decide (x > scale) != inverse
  let lower := (top - 1074) + (1073 - top)
  match y ≥ scale * pow2 64 || lower * y ≥ 1075 * scale with
  | true => limit negative grows
  | false =>
    match y % scale == 0 && y / scale ≤ 64 with
    | true => integral negative inverse x top (y / scale)
    | false => approximate negative grows x top y

private abbrev oneBits : Nat := 0x3ff0000000000000
private abbrev twoBits : Nat := 0x4000000000000000

/-- Infinite exponents give unsigned limits, including at negative
infinity and negative zero. Either unit magnitude instead gives NaN. -/
private def unbounded (base : JS.Number) (inverse : Bool) : JS.Number :=
  match base with
  | .nan => .nan
  | .infinity _ => limit false (!inverse)
  | .finite _ m =>
    if m.val = oneBits then .nan
    else limit false (decide (m.val > oneBits) != inverse)

/-- Number::exponentiate, shared by `**` and `Math.pow`. Oddness is a
residue of the exact binary64 magnitude, even beyond the safe integers. -/
def pow (base exp : JS.Number) : JS.Number :=
  match exp with
  | .nan => .nan
  | .infinity inverse => unbounded base inverse
  | .finite inverse b =>
    match b.val == 0, b.val == oneBits, b.val == twoBits && !inverse with
    | true, _, _ => ofNat 1
    | _, true, _ => if inverse then div (ofNat 1) base else base
    | _, _, true => mul base base
    | _, _, _ =>
      let y := units b.val
      let odd := y % (2 * scale) == scale
      match base with
      | .nan => .nan
      | .infinity s => limit (s && odd) (!inverse)
      | .finite s a =>
        let negative := s && odd
        match a.val == 0, s && y % scale != 0, a.val == oneBits with
        | true, _, _ => limit negative inverse
        | _, true, _ => .nan
        | _, _, true => if negative then ofInt (-1) else ofNat 1
        | _, _, _ => magnitude negative inverse (units a.val) y

@[simp] theorem pow_nan (x : JS.Number) : pow x .nan = .nan := rfl
@[simp] theorem pow_zero (x : JS.Number) (s : Bool) : pow x (.finite s 0) = ofNat 1 := rfl
@[simp] theorem pow_one (x : JS.Number) : pow x (ofNat 1) = x := rfl
theorem pow_reciprocal (x : JS.Number) : pow x (ofInt (-1)) = div (ofNat 1) x := rfl
theorem pow_square (x : JS.Number) : pow x (ofNat 2) = mul x x := rfl

/-- A negative finite, nonzero base rejects any fractional exponent.
In particular this domain check precedes all magnitude approximations. -/
theorem negative_fractional (a b : Fin 0x7ff0000000000000) (inverse : Bool)
    (ha : a.val ≠ 0) (hb : units b.val % scale ≠ 0) :
    pow (.finite true a) (.finite inverse b) = .nan := by
  have nz : b.val ≠ 0 := by intro h; exact hb (by rw [h]; decide +kernel)
  have n1 : b.val ≠ oneBits := by intro h; exact hb (by rw [h]; decide +kernel)
  have n2 : b.val ≠ twoBits := by intro h; exact hb (by rw [h]; decide +kernel)
  simp [pow, nz, n1, n2]
  rw [beq_eq_false_iff_ne.mpr ha, bne_iff_ne.mpr hb]
  cases (a.val == oneBits) <;> rfl

private theorem sign_limit (s grows : Bool) : (limit s grows).signBit = s := by
  cases grows <;> rfl

private theorem sign_round (s : Bool) (n d : Nat) : (roundUnits s n d).signBit = s := by
  simp only [roundUnits]
  split <;> rfl

private theorem sign_magnitude (s inverse : Bool) (x y : Nat) :
    (magnitude s inverse x y).signBit = s := by
  simp only [magnitude]
  split
  · exact sign_limit _ _
  split
  · cases inverse <;> exact sign_round _ _ _
  · simp only [approximate, apply_ite signBit, sign_limit, sign_round, ite_self]

/-- For a negative finite base, even negative zero, an integral power
keeps a negative sign precisely for an odd exponent. This holds regardless
of rounding, including overflow and underflow. -/
theorem integral_sign (a b : Fin 0x7ff0000000000000) (inverse : Bool)
    (hb : units b.val % scale = 0) :
    (pow (.finite true a) (.finite inverse b)).signBit = (units b.val % (2 * scale) == scale) := by
  have negOne : (ofInt (-1)).signBit = true := by decide +kernel
  have one : (ofNat 1).signBit = false := by decide +kernel
  have base : (finite true a).signBit = true := rfl
  have square : (mul (.finite true a) (.finite true a)).signBit = false := by
    rw [mul, sign_round]
    rfl
  have reciprocal : (div (ofNat 1) (.finite true a)).signBit = true := by
    have e : ofNat 1 = .finite false 0x3ff0000000000000 := by decide +kernel
    rw [e, div]
    split
    · rfl
    · exact sign_round _ _ _
  simp only [pow, hb, bne_self_eq_false, Bool.and_false, Bool.true_and]
  split
  · rename_i h
    rw [one, beq_iff_eq.mp h]
    decide +kernel
  · rename_i h _
    rw [apply_ite signBit, reciprocal, base, ite_self, beq_iff_eq.mp h]
    decide +kernel
  · rename_i h _ _
    rw [square, beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]
    decide +kernel
  split
  · exact sign_limit _ _
  · rename_i h _
    cases h
  · rw [apply_ite signBit, negOne, one]
    cases (units b.val % (2 * scale) == scale) <;> rfl
  · exact sign_magnitude _ _ _ _

/-- Given an approximation less than half a grid interval from an exact
grid point, the 256-to-160 bit reduction recovers the point. In particular,
this applies to any binary64 midpoint on the normalized factor's grid. -/
theorem recover_grid_point (factor target : Nat)
    (lo : target * 2^96 < factor + 2^95) (hi : factor < target * 2^96 + 2^95) :
    roundEven factor (pow2 96) = target := by
  rw [show pow2 96 = 2^96 by decide +kernel]
  simp only [roundEven]
  split <;> omega

example : pow negZero (ofInt (-3)) = negInf := by decide +kernel
example : pow negInf (ofInt (-3)) = negZero := by decide +kernel
example : pow (ofInt (-1)) posInf = .nan := by decide +kernel
example : pow (ofInt (-2)) (ofBits 0x3fe0000000000000) = .nan := by decide +kernel
example : pow (ofNat 2) (ofBits 0x3fe0000000000000) =
    ofBits 0x3ff6a09e667f3bcd := by decide +kernel

end Leaner.Source.Power
