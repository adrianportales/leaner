import Leaner.Theorems.Encoding
import Leaner.Theorems.Number

namespace JS.Number

/-- A proof obligation for switching to mathematical integer reasoning. -/
def Safe (n : Int) : Prop := n.natAbs < 2^53

private theorem signed_magnitude (n : Int) :
    signed (decide (n < 0)) (n.natAbs * scale) = n * (scale : Int) := by
  have h : signed (decide (n < 0)) n.natAbs = n := by
    simp only [signed, decide_eq_true_eq]
    split <;> omega
  calc
    _ = signed (decide (n < 0)) n.natAbs * (scale : Int) := by
      cases decide (n < 0) <;> simp [signed, Int.neg_mul]
    _ = _ := by rw [h]

private theorem not_neg_zero (n : Int) (m : Nat) (h : units m = n.natAbs * scale) :
    ¬ (n < 0 ∧ m = 0) := by
  rintro ⟨neg, rfl⟩
  have pos := Nat.mul_pos (show 0 < n.natAbs by omega) (show 0 < scale by decide)
  change 0 = n.natAbs * scale at h
  omega

/-- Safe operands are exact. The result still undergoes binary64 rounding,
which is precisely what ofInt computes on the right hand side. -/
theorem add_ofInt (a b : Int) (ha : Safe a) (hb : Safe b) :
    add (ofInt a) (ofInt b) = ofInt (a + b) := by
  obtain ⟨m, em, hm⟩ := ofInt_encoding a ha
  obtain ⟨n, en, hn⟩ := ofInt_encoding b hb
  have nz := not_neg_zero a m.val hm
  rw [em, en, add]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [if_neg (by simp_all), hm, hn, signed_magnitude, signed_magnitude, ofInt, Int.add_mul]

theorem sub_ofInt (a b : Int) (ha : Safe a) (hb : Safe b) :
    sub (ofInt a) (ofInt b) = ofInt (a - b) := by
  obtain ⟨m, em, hm⟩ := ofInt_encoding a ha
  obtain ⟨n, en, hn⟩ := ofInt_encoding b hb
  have nz := not_neg_zero a m.val hm
  have flip (s : Bool) (u : Nat) : signed (!s) u = -signed s u := by
    cases s <;> simp [signed]
  rw [em, en, sub, neg, add]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [if_neg (by simp_all), hm, hn, flip, signed_magnitude, signed_magnitude,
    ofInt, Int.sub_mul, Int.sub_eq_add_neg]

/-- Adding a result-range hypothesis rules out rounding altogether. -/
theorem add_exact (a b : Int) (ha : Safe a) (hb : Safe b) (hs : Safe (a + b)) :
    truncInt (add (ofInt a) (ofInt b)) = a + b := by
  rw [add_ofInt a b ha hb, truncInt_ofInt _ hs]

theorem sub_exact (a b : Int) (ha : Safe a) (hb : Safe b) (hs : Safe (a - b)) :
    truncInt (sub (ofInt a) (ofInt b)) = a - b := by
  rw [sub_ofInt a b ha hb, truncInt_ofInt _ hs]

private theorem product_sign (a b : Int) (hne : a * b ≠ 0) :
    (decide (a < 0) != decide (b < 0)) = decide (a * b < 0) := by
  rw [Ne, Int.mul_eq_zero] at hne
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have h := Int.mul_nonneg_of_nonpos_of_nonpos (Int.le_of_lt ha) (Int.le_of_lt hb)
    simp [ha, hb, Int.not_lt.mpr h]
  · simp [ha, hb, Int.mul_neg_of_neg_of_pos ha (show 0 < b by omega)]
  · simp [ha, hb, Int.mul_neg_of_pos_of_neg (show 0 < a by omega) hb]
  · have h := Int.mul_nonneg (Int.not_lt.mp ha) (Int.not_lt.mp hb)
    simp [ha, hb, Int.not_lt.mpr h]

/-- Zero products need separate treatment because zero times a negative
integer produces negative zero, which ofInt cannot express. -/
theorem mul_ofInt (a b : Int) (ha : Safe a) (hb : Safe b) (hne : a * b ≠ 0) :
    mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  obtain ⟨m, em, hm⟩ := ofInt_encoding a ha
  obtain ⟨n, en, hn⟩ := ofInt_encoding b hb
  have rearrange : a.natAbs * scale * (b.natAbs * scale) =
      scale * ((a * b).natAbs * scale) := by
    rw [Int.natAbs_mul, Nat.mul_comm a.natAbs scale, Nat.mul_assoc, Nat.mul_assoc]
  rw [em, en, mul, hm, hn, rearrange, roundUnits_cancel _ _ _ (by decide), product_sign a b hne]
  exact (ofInt_eq_roundUnits _).symm

theorem mul_exact (a b : Int) (ha : Safe a) (hb : Safe b) (hp : Safe (a * b)) :
    truncInt (mul (ofInt a) (ofInt b)) = a * b := by
  by_cases hz : a * b = 0
  · obtain ⟨m, em, hm⟩ := ofInt_encoding a ha
    obtain ⟨n, en, hn⟩ := ofInt_encoding b hb
    rw [em, en, mul, hm, hn, hz]
    have zeroMag : a.natAbs * scale * (b.natAbs * scale) = 0 := by
      rcases Int.mul_eq_zero.mp hz with h | h <;> simp [h]
    rw [zeroMag]
    cases (decide (a < 0) != decide (b < 0)) <;> rfl
  · rw [mul_ofInt a b ha hb hz, truncInt_ofInt _ hp]

end JS.Number
