import Quota

namespace Quota

theorem grant_bounds (available requested : Int) (h : 0 ≤ available) :
    0 ≤ grant available requested ∧ grant available requested ≤ available := by
  unfold grant
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · omega
  · split <;> omega

-- The stronger induction hypothesis covers the partial total after any prefix.
private theorem fold_bounds (available : Int) (requests : List Request)
    (used : Int) (lo : 0 ≤ used) (hi : used ≤ available) :
    let result := requests.foldl (fun acc req =>
      if req.enabled then acc + grant (available - acc) req.amount else acc) used
    0 ≤ result ∧ result ≤ available := by
  induction requests generalizing used with
  | nil => exact ⟨lo, hi⟩
  | cons req tail ih =>
    simp only [List.foldl_cons]
    have bounds := grant_bounds (available - used) req.amount (by omega)
    have step : 0 ≤ used + grant (available - used) req.amount ∧
        used + grant (available - used) req.amount ≤ available := by omega
    apply ih
    · split
      · exact step.1
      · exact lo
    · split
      · exact step.2
      · exact hi

theorem allocate_bounds (available : Int) (requests : List Request)
    (h : 0 ≤ available) :
    0 ≤ allocate available requests ∧ allocate available requests ≤ available :=
  fold_bounds available requests 0 (by decide) h

example : allocate 10 [⟨3, true⟩, ⟨99, false⟩, ⟨-1, true⟩, ⟨9, true⟩] = 10 := by decide

#print axioms allocate_bounds

end Quota
