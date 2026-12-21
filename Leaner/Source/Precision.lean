import Leaner.Runtime.Number

/-!
ECMA-262 2025 §§21.3.2.17, 21.3.2.18 and 21.3.2.33 on Number inputs.
Use integer ratios throughout. In particular the binary16 conversion
rounds the binary64 input directly, without a binary32 intermediate.
-/
namespace Leaner.Source.Precision

open JS.Number

/-- The quantum is a power of two in units of 2⁻¹⁰⁷⁴. Cap its exponent
from below at the target format's subnormal spacing. After rounding
once to that grid the result is either an exact binary64 value or an
overflow to infinity in the target format. -/
private def narrow (fractionBits leastShift overflowShift : Nat) : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    let step := pow2 (max leastShift (topBit 12 n - fractionBits))
    let rounded := roundEven n step * step
    if rounded ≥ pow2 overflowShift then .infinity s else roundUnits s rounded 1
  | x => x

/-- Binary32 has 23 fraction bits and spacing 2⁻¹⁴⁹ for subnormals. -/
def fround := narrow 23 (1074 - 149) (1074 + 128)

/-- Binary16 has 10 fraction bits and spacing 2⁻²⁴ for subnormals. -/
def f16round := narrow 10 (1074 - 24) (1074 + 16)

private theorem neg_roundUnits (s : Bool) (n : Nat) :
    roundUnits (!s) n 1 = (roundUnits s n 1).neg := by
  simp only [roundUnits]
  split <;> rfl

private theorem narrow_neg (f l o : Nat) (x : JS.Number) :
    narrow f l o x.neg = (narrow f l o x).neg := by
  cases x with
  | finite s m =>
    rw [neg, narrow, narrow]
    split
    · rfl
    · exact neg_roundUnits _ _
  | _ => rfl

theorem fround_neg (x : JS.Number) : fround x.neg = (fround x).neg :=
  narrow_neg _ _ _ x

theorem f16round_neg (x : JS.Number) : f16round x.neg = (f16round x).neg :=
  narrow_neg _ _ _ x

/-- Search the half-open interval [lo, lo + 2^bits) one bit at a time. -/
private def root (n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | k + 1, lo =>
    let mid := lo + 2^k
    root n k (if mid * mid ≤ n then mid else lo)

private theorem root_bounds (n bits lo : Nat)
    (lower : lo * lo ≤ n) (upper : n < (lo + 2^bits) * (lo + 2^bits)) :
    let r := root n bits lo
    r * r ≤ n ∧ n < (r + 1) * (r + 1) := by
  induction bits generalizing lo with
  | zero => exact ⟨lower, upper⟩
  | succ k ih =>
    rw [root]
    split
    · rename_i h
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at upper
      exact ih _ h upper
    · rename_i h
      exact ih lo lower (Nat.lt_of_not_ge h)

/-- The integer part of a 53-bit significand for the root. -/
def floorRoot (radicand step : Nat) : Nat := root (radicand / (step * step)) 53 0

/-- If the root fits in the chosen grid, the two candidate points
bracket the original radicand even when division discarded a remainder. -/
theorem floorRoot_bounds (radicand step : Nat) (hs : 0 < step)
    (fits : radicand < (2^53 * 2^53) * (step * step)) :
    let r := floorRoot radicand step
    r * r * (step * step) ≤ radicand ∧
      radicand < (r + 1) * (r + 1) * (step * step) := by
  have pos := Nat.mul_pos hs hs
  have upper := (Nat.div_lt_iff_lt_mul pos).mpr fits
  have b := root_bounds (radicand / (step * step)) 53 0 (Nat.zero_le _)
    (by simpa only [Nat.zero_add] using upper)
  exact ⟨(Nat.le_div_iff_mul_le pos).mp b.1, (Nat.div_lt_iff_lt_mul pos).mp b.2⟩

/-- For a positive finite input with magnitude n in subnormal units,
the square of its exact root in those units is n * 2^1074. Even the root
of the least positive subnormal is normal. Find the 53-bit floor and
compare the *original* radicand with the exact squared midpoint. -/
private def positiveRoot (n : Nat) : JS.Number :=
  let radicand := n * scale
  let step := pow2 (topBit 12 radicand / 2 - 52)
  let lower := floorRoot radicand step
  let twiceMid := (2 * lower + 1) * step
  let boundary := twiceMid * twiceMid
  let up := 4 * radicand > boundary || (4 * radicand == boundary && lower % 2 == 1)
  roundUnits false ((if up then lower + 1 else lower) * step) 1

def sqrt : JS.Number → JS.Number
  | .nan | .infinity true => .nan
  | .infinity false => posInf
  | .finite negative m =>
    if m.val = 0 then .finite negative m
    else if negative then .nan else positiveRoot (units m.val)

theorem sqrt_negative (m : Fin 0x7ff0000000000000) (h : m.val ≠ 0) :
    sqrt (.finite true m) = .nan := by
  rw [sqrt, if_neg h]
  rfl

theorem signed_zero (s : Bool) :
    fround (.finite s 0) = .finite s 0 ∧
    f16round (.finite s 0) = .finite s 0 ∧
    sqrt (.finite s 0) = .finite s 0 := by
  cases s <;> decide +kernel

-- Midpoint, immediate successor and double-rounding discriminator.
example : f16round (ofBits 0x3ff0020000000000) = ofNat 1 := by decide +kernel
example : f16round (ofBits 0x3ff0020000000001) = ofBits 0x3ff0040000000000 := by decide +kernel
example : f16round (fround (ofBits 0x3ff0020000000001)) = ofNat 1 := by decide +kernel
example : fround (ofBits 0x3ff0000010000001) = ofBits 0x3ff0000020000000 := by decide +kernel

-- Underflow and overflow boundaries for both formats.
example : f16round (ofBits 0xbe60000000000000) = negZero := by decide +kernel
example : f16round (ofBits 0x3e60000000000001) = ofBits 0x3e70000000000000 := by decide +kernel
example : f16round (ofNat 65519) = ofNat 65504 := by decide +kernel
example : f16round (ofNat 65520) = posInf := by decide +kernel
example : fround (ofBits 0x3690000000000000) = zero := by decide +kernel
example : fround (ofBits 0x3690000000000001) = ofBits 0x36a0000000000000 := by decide +kernel
example : fround (ofBits 0x47efffffefffffff) = ofBits 0x47efffffe0000000 := by decide +kernel
example : fround (ofBits 0x47effffff0000000) = posInf := by decide +kernel

example : sqrt negInf = .nan := rfl
example : sqrt (ofNat 2) = ofBits 0x3ff6a09e667f3bcd := by decide +kernel
example : sqrt (ofBits 1) = ofBits 0x1e60000000000000 := by decide +kernel
example : sqrt (ofBits 0x7fefffffffffffff) = ofBits 0x5fefffffffffffff := by decide +kernel

end Leaner.Source.Precision
