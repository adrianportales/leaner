import Erasure

/- This part concerns the generated Lean function on lists of records.
Iteration, reads and effects of JavaScript objects are separate obligations. -/
namespace ErasureClaims
open Quota

def demand : List Request → Int
  | [] => 0
  | q :: qs => (if q.enabled then max 0 q.amount else 0) + demand qs

private theorem demand_nonneg (qs : List Request) : 0 ≤ demand qs := by
  induction qs with
  | nil => exact Int.le_refl _
  | cons q qs ih => simp only [demand]; split <;> omega

private theorem add_enabled (a used q r : Int) (lo : 0 ≤ used) (hi : used ≤ a) (hr : 0 ≤ r) :
    let updated := used + max 0 (min (a - used) q)
    0 ≤ updated ∧ updated ≤ a ∧
    min a (updated + r) = min a (used + (max 0 q + r)) := by
  dsimp only
  by_cases neg : q ≤ 0
  · rw [Int.min_eq_right (by omega : q ≤ a - used), Int.max_eq_left neg]
    rw [Int.zero_add, Int.add_zero]
    exact ⟨lo, hi, rfl⟩
  by_cases fits : q ≤ a - used
  · rw [Int.min_eq_right fits, Int.max_eq_right (by omega : 0 ≤ q)]
    exact ⟨by omega, by omega, by rw [Int.add_assoc]⟩
  · rw [Int.min_eq_left (by omega : a - used ≤ q), Int.max_eq_right (by omega : 0 ≤ a - used),
        Int.max_eq_right (by omega : 0 ≤ q)]
    exact ⟨by omega, by omega, by omega⟩

private theorem remaining (a : Int) (qs : List Request) (used : Int)
    (lo : 0 ≤ used) (hi : used ≤ a) :
    qs.foldl (fun u q => if q.enabled then u + grant (a - u) q.amount else u) used =
      min a (used + demand qs) := by
  induction qs generalizing used with
  | nil => simp only [List.foldl_nil, demand]; omega
  | cons q qs ih =>
    have policy := (grantPolicy (a - used) q.amount).2.2
    have rest := demand_nonneg qs
    simp only [List.foldl_cons, demand]
    split
    · rw [policy]
      obtain ⟨lower, upper, step⟩ := add_enabled a used q.amount (demand qs) lo hi rest
      exact (ih _ lower upper).trans step
    · rw [ih _ lo hi]
      omega

theorem allocateExact (a : Int) (qs : List Request) (h : 0 ≤ a) :
    allocate a qs = min a (demand qs) := by
  simpa only [Int.zero_add] using remaining a qs 0 (Int.le_refl _) h

theorem allocateBounds (a : Int) (qs : List Request) (h : 0 ≤ a) :
    0 ≤ allocate a qs ∧ allocate a qs ≤ a := by
  rw [allocateExact a qs h]
  exact ⟨Int.le_min.mpr ⟨h, demand_nonneg qs⟩, Int.min_le_left _ _⟩

example : allocate 2 [⟨1, true⟩] = 1 := by decide +kernel
example : allocate 7 [⟨-1, true⟩, ⟨80, false⟩, ⟨3, true⟩] = 3 := by decide +kernel

#print axioms allocateExact
#print axioms allocateBounds
end ErasureClaims
