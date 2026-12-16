import Leaner.Theorems.Integers

namespace JS.Number

set_option autoImplicit false

private theorem div_mono {m n d : Nat} (hd : 0 < d) (h : m ≤ n) : m / d ≤ n / d :=
  (Nat.le_div_iff_mul_le hd).2 (Nat.le_trans (Nat.div_mul_le_self m d) h)

/-- Unsigned binary64 magnitudes are ordered by their decoded subnormal-unit count.
The first normal exponent continues the subnormal range. Each successive exponent
doubles the spacing and starts above the preceding significands. -/
theorem units_mono {a b : Nat} (h : a ≤ b) : units a ≤ units b := by
  have w : 0 < width := by decide
  have he := div_mono w h
  simp only [units, pow2_eq]
  by_cases ha : a / width = 0
  · rw [if_pos ha]
    split
    · exact h
    · have small := Nat.lt_of_div_eq_zero w ha
      exact Nat.le_trans (by omega : a ≤ width + b % width)
        (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have pa := Nat.pos_of_ne_zero ha
  have hb := Nat.ne_of_gt (Nat.lt_of_lt_of_le pa he)
  rw [if_neg ha, if_neg hb]
  by_cases eq : a / width = b / width
  · rw [eq]
    have da := Nat.div_add_mod a width
    have db := Nat.div_add_mod b width
    rw [eq] at da
    exact Nat.mul_le_mul_right _ (by omega)
  · have step : a / width - 1 + 1 ≤ b / width - 1 := by omega
    have ma := Nat.mod_lt a w
    calc
      _ ≤ (width * 2) * 2^(a / width - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = width * 2^(a / width - 1 + 1) := by
        rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.pow_succ]
      _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) step)

private theorem truncMagnitude_mono {a b : Nat} (h : a ≤ b) :
    units a / scale ≤ units b / scale :=
  div_mono (by decide) (units_mono h)

/-- Truncation toward zero is monotone on finite numbers, including signed zeros. -/
theorem truncInt_mono (x y : JS.Number) (h : le x y = true)
    (hx : isFinite x = true) (hy : isFinite y = true) : truncInt x ≤ truncInt y := by
  cases x <;> cases y <;> try contradiction
  rename_i s m t n
  cases s <;> cases t <;> simp [le, isNaN, orderKey, truncInt, signed] at h ⊢
  · exact truncMagnitude_mono h
  · have hm : m.val = 0 := by omega
    have hn : n.val = 0 := by omega
    rw [hm, hn]
    decide
  · exact truncMagnitude_mono h

theorem isFinite_ofInt (a : Int) (ha : Safe a) : isFinite (ofInt a) = true := by
  obtain ⟨m, em, _⟩ := ofInt_encoding a ha
  rw [em]
  rfl

theorem isNaN_ofInt (a : Int) (ha : Safe a) : isNaN (ofInt a) = false := by
  obtain ⟨m, em, _⟩ := ofInt_encoding a ha
  rw [em]
  rfl

private theorem le_of_orderKey_ofInt_le (a b : Int) (ha : Safe a) (hb : Safe b)
    (h : (ofInt a).orderKey ≤ (ofInt b).orderKey) : a ≤ b := by
  have hle : le (ofInt a) (ofInt b) = true := by
    simp [le, isNaN_ofInt a ha, isNaN_ofInt b hb, h]
  have ht := truncInt_mono _ _ hle (isFinite_ofInt a ha) (isFinite_ofInt b hb)
  simpa only [truncInt_ofInt a ha, truncInt_ofInt b hb] using ht

/-- Exact safe-integer encodings preserve and reflect order. -/
theorem orderKey_ofInt_le_iff (a b : Int) (ha : Safe a) (hb : Safe b) :
    (ofInt a).orderKey ≤ (ofInt b).orderKey ↔ a ≤ b := by
  refine ⟨le_of_orderKey_ofInt_le a b ha hb, ?_⟩
  intro hab
  by_cases h : (ofInt b).orderKey ≤ (ofInt a).orderKey
  · have hba := le_of_orderKey_ofInt_le b a hb ha h
    rw [Int.le_antisymm hab hba]
    exact Int.le_refl _
  · omega

theorem lt_ofInt (a b : Int) (ha : Safe a) (hb : Safe b) :
    lt (ofInt a) (ofInt b) = decide (a < b) := by
  simp only [lt, isNaN_ofInt a ha, isNaN_ofInt b hb, Bool.not_false, Bool.true_and]
  apply decide_eq_decide.mpr
  have h := orderKey_ofInt_le_iff b a hb ha
  omega

theorem gt_ofInt (a b : Int) (ha : Safe a) (hb : Safe b) :
    gt (ofInt a) (ofInt b) = decide (a > b) :=
  lt_ofInt b a hb ha

end JS.Number
