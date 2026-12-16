import Leaner.Theorems.Rounding

namespace JS.Number

set_option autoImplicit false

private theorem units_pack (shift q : Nat) (lo : width ≤ q) (hi : q < 2 * width) :
    units (shift * width + q) = q * pow2 shift := by
  have hdiv : q / width = 1 :=
    Nat.div_eq_of_lt_le (by simpa using lo) hi
  have hmod := Nat.div_add_mod q width
  rw [hdiv, Nat.mul_one] at hmod
  unfold units
  rw [Nat.add_comm (shift * width) q, Nat.add_mul_div_right _ _ (by decide : 0 < width),
      hdiv, Nat.add_mul_mod_self_right, hmod]
  simp [Nat.add_comm 1 shift]

-- Every nonzero safe integer lies in the normal range. Its exact magnitude
-- in subnormal units has at least 1074 trailing zero bits. Consequently the
-- selected spacing divides the magnitude and rounding discards no information.
set_option exponentiation.threshold 1127 in
private theorem encode_magnitude (n : Nat) (hi : n < 2^53) (s : Bool) :
    ∃ m : Fin 0x7ff0000000000000,
      roundUnits s (n * scale) 1 = .finite s m ∧ units m.val = n * scale := by
  by_cases h : n = 0
  · subst n
    rw [Nat.zero_mul]
    exact ⟨0, rfl, rfl⟩
  let u := n * scale
  have hu : 0 < u := Nat.mul_pos (Nat.pos_of_ne_zero h) (by decide : 0 < scale)
  have ulo : 2^1074 ≤ u :=
    Nat.le_trans (Nat.le_of_eq (pow2_eq 1074).symm) (Nat.le_mul_of_pos_left scale (Nat.pos_of_ne_zero h))
  have uhi : u < 2^1127 := by
    rw [show 1127 = 53 + 1074 by decide, Nat.pow_add, ← pow2_eq 1074]
    exact Nat.mul_lt_mul_of_pos_right hi (by decide : 0 < scale)
  have loglo := (Nat.le_log2 (Nat.ne_of_gt hu)).2 ulo
  have loghi := (Nat.log2_lt (Nat.ne_of_gt hu)).2 uhi
  let shift := u.log2 - 52
  have shift_hi : shift ≤ 1074 := by omega
  let step := pow2 shift
  have step_eq : step = 2^shift := pow2_eq shift
  have pos : 0 < step := by
    rw [step_eq]
    exact Nat.two_pow_pos _
  have divides : step ∣ u := by
    apply Nat.dvd_mul_left_of_dvd
    rw [step_eq]
    rw [show scale = 2^1074 from pow2_eq 1074]
    exact Nat.pow_dvd_pow 2 shift_hi
  -- The significand q includes the implicit leading 1.
  let q := u / step
  have qlo : width ≤ q := by
    apply (Nat.le_div_iff_mul_le pos).2
    rw [show width = 2^52 by decide, step_eq, ← Nat.pow_add,
        show 52 + shift = u.log2 by omega]
    exact Nat.log2_self_le (Nat.ne_of_gt hu)
  have qhi : q < 2 * width := by
    apply (Nat.div_lt_iff_lt_mul pos).2
    rw [show 2 * width = 2^53 by decide, step_eq, ← Nat.pow_add,
        show 53 + shift = u.log2 + 1 by omega]
    exact Nat.lt_log2_self
  have mag_lt : shift * width + q < 0x7ff0000000000000 := by
    unfold width at qhi ⊢
    omega
  refine ⟨⟨shift * width + q, mag_lt⟩, ?_, ?_⟩
  · have msb : topBit 12 u = u.log2 := by
      apply topBit_eq_log2
      rw [pow2_eq (pow2 12)]
      exact Nat.lt_of_lt_of_le uhi (Nat.pow_le_pow_right (by decide) (by decide))
    have rounded : roundEven u step = q := by
      exact (congrArg (fun v => roundEven v step) (Nat.div_mul_cancel divides).symm).trans
        (roundEven_mul _ _ pos)
    change roundUnits s u 1 = _
    unfold roundUnits
    simp only [Nat.div_one, msb, Nat.one_mul, ← show shift = u.log2 - 52 from rfl,
        ← show step = pow2 shift from rfl, rounded, dif_pos mag_lt]
  · exact (units_pack shift q qlo qhi).trans (Nat.div_mul_cancel divides)

theorem ofInt_eq_roundUnits (i : Int) :
    ofInt i = roundUnits (decide (i < 0)) (i.natAbs * scale) 1 := by
  have sign : decide (i * (scale : Int) < 0) = decide (i < 0) := by
    apply decide_eq_decide.mpr
    constructor
    · intro h
      by_cases neg : i < 0
      · exact neg
      · exact False.elim (Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp neg) (by decide)) h)
    · exact fun h => Int.mul_neg_of_neg_of_pos h (by decide)
  unfold ofInt fromUnits
  rw [sign, Int.natAbs_mul, Int.natAbs_ofNat]

/-- Every source integer in the JavaScript safe range encodes exactly. -/
theorem ofInt_encoding (i : Int) (hi : i.natAbs < 2^53) :
    ∃ m : Fin 0x7ff0000000000000,
      ofInt i = .finite (decide (i < 0)) m ∧ units m.val = i.natAbs * scale := by
  rw [ofInt_eq_roundUnits]
  exact encode_magnitude i.natAbs hi _

theorem truncInt_ofInt (i : Int) (hi : i.natAbs < 2^53) : truncInt (ofInt i) = i := by
  obtain ⟨m, eq, value⟩ := ofInt_encoding i hi
  rw [eq, truncInt, value, Nat.mul_div_cancel _ (by decide : 0 < scale)]
  unfold signed
  split <;> simp_all only [decide_eq_true_eq] <;> omega

end JS.Number
