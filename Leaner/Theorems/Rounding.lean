import Leaner.Runtime.Binary64

namespace JS.Number

theorem pow2_eq (n : Nat) : pow2 n = 2 ^ n := by
  simp [pow2, Nat.shiftLeft_eq]

/-- The executable fixed-depth search computes the mathematical exponent
whenever it has enough steps to cover the input. -/
theorem topBit_eq_log2 (k n : Nat) (h : n < pow2 (pow2 k)) :
    topBit k n = n.log2 := by
  induction k generalizing n with
  | zero =>
    change n < 2 at h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [topBit, Nat.log2]
  | succ k ih =>
    simp only [topBit]
    split
    · rename_i branch
      rw [pow2_eq (pow2 k)] at branch ⊢
      have pos : 0 < 2 ^ pow2 k := Nat.pow_pos (by decide)
      have nz : n ≠ 0 := by omega
      have qpos : 0 < n / 2 ^ pow2 k := Nat.div_pos branch pos
      have small : n / 2 ^ pow2 k < pow2 (pow2 k) := by
        rw [pow2_eq (pow2 k), Nat.div_lt_iff_lt_mul pos, ← Nat.pow_add]
        simpa only [pow2_eq, Nat.pow_succ 2 k, Nat.mul_two] using h
      rw [ih _ small]
      apply Nat.le_antisymm
      · rw [Nat.le_log2 nz, Nat.pow_add, ← Nat.le_div_iff_mul_le pos]
        exact Nat.log2_self_le (by omega)
      · apply Nat.le_of_lt_succ
        rw [Nat.log2_lt nz, Nat.succ_eq_add_one, Nat.add_right_comm _ (pow2 k) 1,
          Nat.pow_add 2 (_ + 1) (pow2 k), ← Nat.div_lt_iff_lt_mul pos]
        exact Nat.lt_log2_self
    · exact ih _ (by omega)

/-- The rounding rule is exact on multiples of the spacing. -/
theorem roundEven_mul (m d : Nat) (hd : 0 < d) : roundEven (m * d) d = m := by
  simp [roundEven, Nat.mul_div_cancel _ hd, Nat.mul_mod_left, Nat.ne_of_gt hd, Nat.ne_of_lt hd]

/-- At an exact midpoint the least significant retained bit is even. -/
theorem roundEven_tie (n d : Nat) (tie : 2 * (n % d) = d) :
    roundEven n d % 2 = 0 := by
  simp only [roundEven]
  split <;> omega

/-- The rounded answer differs from the exact quotient by at most 1/2.
The inequalities are cross-multiplied to avoid a rational library. -/
theorem roundEven_nearest (n d : Nat) (hd : 0 < d) :
    2 * (d * roundEven n d) ≤ 2 * n + d ∧
    2 * n ≤ 2 * (d * roundEven n d) + d := by
  have decomp := Nat.div_add_mod n d
  have bound := Nat.mod_lt n hd
  simp only [roundEven]
  split
  · rw [Nat.mul_succ]
    omega
  · omega

theorem roundEven_cancel (n d k : Nat) (hk : 0 < k) :
    roundEven (k * n) (k * d) = roundEven n d := by
  have inj (a b : Nat) : k * a = k * b ↔ a = b := ⟨Nat.mul_left_cancel hk, congrArg _⟩
  simp only [roundEven, Nat.mul_div_mul_left _ _ hk, Nat.mul_mod_mul_left,
    Nat.mul_left_comm 2 k, gt_iff_lt, Nat.mul_lt_mul_left hk, inj]

theorem roundUnits_cancel (s : Bool) (n k : Nat) (hk : 0 < k) :
    roundUnits s (k * n) k = roundUnits s n 1 := by
  simp only [roundUnits, Nat.mul_div_cancel_left _ hk, Nat.div_one,
    roundEven_cancel _ _ _ hk, Nat.one_mul]

end JS.Number
