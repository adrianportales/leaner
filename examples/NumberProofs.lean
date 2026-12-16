import Numbers
import Leaner.Theorems

namespace Numbers

open JS.Number

/-- A safe input alone does not guarantee exact intermediate arithmetic. -/
theorem difference_at_max_safe :
    difference (ofInt 9007199254740991) = ofInt 1 := by decide

/-- Integer reasoning is sound when both the input and the intermediate
sum are in range. The conclusion concerns the actual generated definition. -/
theorem difference_safe (x : Int) (hx : Safe x) (hs : Safe (x + 2)) :
    difference (ofInt x) = ofInt 2 := by
  have two : ofBits 0x4000000000000000 = ofInt 2 := by decide
  unfold difference
  rw [two, add_ofInt _ _ hx (by unfold Safe; decide), sub_ofInt _ _ hs hx]
  congr 1
  omega

theorem selfEqual_iff (x : JS.Number) : selfEqual x = true ↔ x.isNaN = false := by
  simp [selfEqual]

theorem sameZero_iff (x : JS.Number) : sameZero x = true ↔ x = negZero := by
  simp [sameZero]
  rfl

example : reciprocal zero = posInf := by decide
example : reciprocal negZero = negInf := by decide
example : difference posInf = .nan := by decide
example : difference negInf = .nan := by decide
example : difference .nan = .nan := by decide

#print axioms difference_safe
#print axioms difference_at_max_safe
#print axioms selfEqual_iff

end Numbers
