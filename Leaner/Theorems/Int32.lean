import Leaner.Theorems.Integers

namespace JS.Number

/-- Truncating to a 32-bit word and interpreting its sign bit maps the
upper half of the unsigned range into the negative signed range. -/
theorem toInt32_upper_half (x : JS.Number) (lo : 2^31 ≤ truncInt x) (hi : truncInt x < 2^32) :
    toInt32 x = truncInt x - 2^32 := by
  change (BitVec.ofInt 32 (truncInt x)).toInt = _
  rw [BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> omega

/-- Bitwise OR with zero exposes the signed 32-bit coercion. -/
@[simp] theorem bitOr_zero (x : JS.Number) :
    bitOr x zero = ofInt (toInt32 x) := by
  change ofInt ((BitVec.ofInt 32 (truncInt x)) ||| 0#32).toInt = _
  rw [BitVec.or_zero]
  rfl

/-- Every signed 32-bit integer survives conversion through Number exactly. -/
theorem toInt32_ofInt (i : Int) (lo : -(2^31) ≤ i) (hi : i < 2^31) :
    toInt32 (ofInt i) = i := by
  have exactInt := truncInt_ofInt i (by omega)
  rw [toInt32_of_bounds _ (by omega) (by omega), exactInt]

end JS.Number
