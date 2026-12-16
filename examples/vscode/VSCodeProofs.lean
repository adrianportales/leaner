import VSCodeUInt
import Leaner.Theorems

/-!
Properties of the two definitions generated from the complete VS Code uint.ts.
All inputs are JS.Number values, including NaN, signed zero and infinities.
-/
namespace VSCode

open JS.Number hiding toUint32

private theorem zero_literal : ofBits 0 = zero := by decide
private theorem byte_literal : ofBits 0x406fe00000000000 = ofInt 255 := by decide
private theorem word_literal : ofBits 0x41efffffffe00000 = ofInt 4294967295 := by decide

private theorem finite_not_nan {x : JS.Number} (h : x.isFinite = true) :
    x.isNaN = false := by
  cases x <;> first | rfl | contradiction

private theorem trunc_le {x y : JS.Number} (hx : x.isFinite = true) (hy : y.isFinite = true)
    (h : x.orderKey ≤ y.orderKey) : x.truncInt ≤ y.truncInt :=
  truncInt_mono x y (by simp [le, finite_not_nan hx, finite_not_nan hy, h]) hx hy

private theorem trunc_zero : zero.truncInt = 0 := by decide

/-- Truncate and clamp into the byte range. Our truncInt convention sends
nonfinite inputs to 0, so positive infinity needs its own case. -/
theorem toUint8_spec (x : JS.Number) :
    toUint8 x = ofInt (if x = posInf then 255 else max 0 (min 255 x.truncInt)) := by
  by_cases hx : x.isFinite = true
  · have hne : x ≠ posInf := by rintro rfl; contradiction
    have f0 : zero.isFinite = true := rfl
    have f255 : (ofInt 255).isFinite = true := by decide
    have t255 : (ofInt 255).truncInt = 255 := by decide
    simp only [toUint8, zero_literal, byte_literal, gt, lt, finite_not_nan hx, finite_not_nan f0,
      finite_not_nan f255, Bool.not_false, Bool.true_and, decide_eq_true_eq, if_neg hne]
    split
    · rename_i neg
      have t := trunc_le hx f0 (Int.le_of_lt neg)
      rw [trunc_zero] at t
      rw [show max 0 (min 255 x.truncInt) = 0 by omega]
      rfl
    · rename_i nonneg
      split
      · rename_i big
        have t := trunc_le f255 hx (Int.le_of_lt big)
        rw [t255] at t
        congr 1
        omega
      · rename_i small
        have lo := trunc_le f0 hx (Int.not_lt.mp nonneg)
        have hi := trunc_le hx f255 (Int.not_lt.mp small)
        rw [trunc_zero] at lo
        rw [t255] at hi
        rw [bitOr_zero, toInt32_of_bounds _ (by omega) (by omega)]
        congr 1
        omega
  · cases x with
    | nan => decide
    | infinity s => cases s <;> decide
    | finite => contradiction

/-- Canonical unsigned byte output. Structural equality even rules out -0. -/
theorem toUint8_range (x : JS.Number) :
    ∃ n : Int, 0 ≤ n ∧ n ≤ 255 ∧ toUint8 x = ofInt n := by
  rw [toUint8_spec]
  split <;> exact ⟨_, by omega, by omega, rfl⟩

theorem toUint8_fixed (n : Int) (lo : 0 ≤ n) (hi : n ≤ 255) :
    toUint8 (ofInt n) = ofInt n := by
  have safe : Safe n := by unfold Safe; omega
  have finite := isFinite_ofInt n safe
  have ne : ofInt n ≠ posInf := by
    intro h
    rw [h] at finite
    contradiction
  rw [toUint8_spec, if_neg ne, truncInt_ofInt n safe]
  congr 1
  omega

theorem toUint8_idempotent (x : JS.Number) :
    toUint8 (toUint8 x) = toUint8 x := by
  obtain ⟨n, lo, hi, eq⟩ := toUint8_range x
  rw [eq, toUint8_fixed n lo hi]

private theorem finite32 : (ofInt 4294967295).isFinite = true := by decide
private theorem finite31 : (ofInt 2147483648).isFinite = true := by decide
private theorem finite_zero : zero.isFinite = true := rfl
private theorem pos31 : zero.orderKey < (ofInt 2147483648).orderKey := by decide

-- Immediately below 2^31 the largest binary64 value still truncates to 2^31 - 1.
-- Monotonicity at the two adjacent encodings establishes the cutoff even for
-- fractional inputs, without assuming the source arguments are integers.
private theorem trunc_cutoff (x : JS.Number) (hx : x.isFinite = true) :
    2147483648 ≤ x.truncInt ↔ (ofInt 2147483648).orderKey ≤ x.orderKey := by
  constructor
  · intro h
    let prev := ofBits 0x41dfffffffffffff
    have adj : prev.orderKey + 1 = (ofInt 2147483648).orderKey := by decide
    have small : prev.truncInt = 2147483647 := by decide
    by_cases hi : x.orderKey ≤ prev.orderKey
    · have fprev : prev.isFinite = true := by decide
      have bound := trunc_le hx fprev hi
      omega
    · omega
  · intro h
    have t := trunc_le finite31 hx h
    rw [show (ofInt 2147483648).truncInt = 2147483648 by decide] at t
    exact t

private theorem trunc_bounds (x : JS.Number) (hx : x.isFinite = true)
    (lo : zero.orderKey ≤ x.orderKey) (hi : x.orderKey ≤ (ofInt 4294967295).orderKey) :
    0 ≤ x.truncInt ∧ x.truncInt < 4294967296 := by
  have a := trunc_le finite_zero hx lo
  have b := trunc_le hx finite32 hi
  rw [trunc_zero] at a
  rw [show (ofInt 4294967295).truncInt = 4294967295 by decide] at b
  omega

private theorem word_test (x : JS.Number) (hx : x.isFinite = true) :
    toUint32 x =
      if x.orderKey < zero.orderKey then zero
      else if (ofInt 4294967295).orderKey < x.orderKey then ofInt 4294967295
      else ofInt x.toInt32 := by
  simp only [toUint32, zero_literal, word_literal, bitOr_zero, gt, lt, finite_not_nan hx,
    finite_not_nan finite_zero, finite_not_nan finite32, Bool.not_false, Bool.true_and,
    decide_eq_true_eq]

/-- The output is negative exactly on the closed interval [2^31, 2^32 - 1].
The statement quantifies over every JS.Number, including fractions and NaN. -/
theorem toUint32_negative_iff (x : JS.Number) :
    lt (toUint32 x) zero = true ↔
      le (ofInt 2147483648) x = true ∧ le x (ofInt 4294967295) = true := by
  by_cases hx : x.isFinite = true
  · simp only [word_test x hx, le, finite_not_nan hx, finite_not_nan finite31,
      finite_not_nan finite32, Bool.not_false, Bool.true_and, decide_eq_true_eq]
    have pos := pos31
    split
    · rw [lt_self]
      simp
      omega
    · rename_i lo
      split
      · rename_i hi
        rw [show lt (ofInt 4294967295) zero = false by decide]
        simp
        omega
      · rename_i hi
        have bounds := trunc_bounds x hx (by omega) (by omega)
        have cut := trunc_cutoff x hx
        have signed := toInt32_bounds x
        have safe : Safe x.toInt32 := by unfold Safe; omega
        rw [show zero = ofInt 0 by decide, lt_ofInt _ _ safe (by unfold Safe; decide),
            decide_eq_true_eq]
        by_cases high : 2147483648 ≤ x.truncInt
        · rw [toInt32_upper_half x high bounds.2]
          omega
        · rw [toInt32_of_bounds x (by omega) (by omega)]
          omega
  · cases x with
    | nan => decide
    | infinity s => cases s <;> decide
    | finite => contradiction

/-- Exact signed result throughout the upper half of the unsigned integer range. -/
theorem toUint32_upper_half (i : Int) (lo : 2147483648 ≤ i) (hi : i ≤ 4294967295) :
    toUint32 (ofInt i) = ofInt (i - 4294967296) := by
  have safe : Safe i := by unfold Safe; omega
  have small : ¬ (ofInt i).orderKey < zero.orderKey := by
    have h := (orderKey_ofInt_le_iff 2147483648 i (by unfold Safe; decide) safe).2 lo
    have p := pos31
    omega
  have big : ¬ (ofInt 4294967295).orderKey < (ofInt i).orderKey :=
    Int.not_lt.mpr ((orderKey_ofInt_le_iff i 4294967295 safe (by unfold Safe; decide)).2 hi)
  have t := truncInt_ofInt i safe
  rw [word_test _ (isFinite_ofInt i safe), if_neg small, if_neg big,
    toInt32_upper_half _ (by omega) (by omega), t, show (2 : Int)^32 = 4294967296 by decide]

theorem toUint32_not_idempotent :
    toUint32 (toUint32 (ofInt 2147483648)) ≠ toUint32 (ofInt 2147483648) := by decide

example : toUint32 (ofInt 2147483647) = ofInt 2147483647 := by decide
example : toUint32 (ofInt 2147483648) = ofInt (-2147483648) := by decide
example : toUint32 (ofInt 4294967295) = ofInt (-1) := by decide
example : toUint32 (ofInt 4294967296) = ofInt 4294967295 := by decide
example : toUint32 .nan = zero := by decide
example : toUint32 posInf = ofInt 4294967295 := by decide

end VSCode
