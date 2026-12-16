import Leaner.Runtime.Number

namespace JS.Number

@[simp] theorem ofBits_toBits (x : JS.Number) : ofBits x.toBits = x := by
  cases x with
  | nan => rfl
  | infinity s => cases s <;> rfl
  | finite s m =>
    have hm := m.isLt
    cases s
    · have a : m.val < 0x8000000000000000 := by omega
      have b : m.val < 0x10000000000000000 := by omega
      simp [toBits, ofBits, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b, hm, Nat.not_le.mpr a]
    · have a : m.val < 0x8000000000000000 := by omega
      have b : 0x8000000000000000 + m.val < 0x10000000000000000 := by omega
      simp [toBits, ofBits, Nat.mod_eq_of_lt b, Nat.add_mod_left, Nat.mod_eq_of_lt a, hm]

theorem toBits_injective {x y : JS.Number} (h : toBits x = toBits y) : x = y := by
  simpa using congrArg ofBits h

@[simp] theorem neg_neg (x : JS.Number) : neg (neg x) = x := by
  cases x <;> simp [neg]

@[simp] theorem isNaN_neg (x : JS.Number) : isNaN (neg x) = isNaN x := by
  cases x <;> rfl

@[simp] theorem neg_zero : neg zero = negZero := rfl
@[simp] theorem neg_negZero : neg negZero = zero := rfl

@[simp] theorem strictEq_self (x : JS.Number) : strictEq x x = !x.isNaN := by
  simp [strictEq, sameValue]

@[simp] theorem sameValue_self (x : JS.Number) : sameValue x x = true := by
  simp [sameValue]

@[simp] theorem sameValue_iff {x y : JS.Number} : sameValue x y = true ↔ x = y := by
  simp [sameValue]

@[simp] theorem strictEq_zeros : strictEq zero negZero = true := rfl
@[simp] theorem sameValue_zeros : sameValue zero negZero = false := by decide
@[simp] theorem strictEq_nan (x : JS.Number) : strictEq x .nan = false := by
  simp [strictEq, isNaN]

@[simp] theorem lt_self (x : JS.Number) : lt x x = false := by simp [lt]
@[simp] theorem le_self (x : JS.Number) : le x x = !x.isNaN := by simp [le]

@[simp] theorem add_nan (x : JS.Number) : add x .nan = .nan := by cases x <;> rfl
@[simp] theorem nan_add (x : JS.Number) : add .nan x = .nan := by cases x <;> rfl

theorem add_comm (x y : JS.Number) : add x y = add y x := by
  cases x <;> cases y <;> try rfl
  · rename_i s t
    cases s <;> cases t <;> rfl
  · rename_i s a t b
    simp only [add, Bool.and_eq_true, beq_iff_eq]
    rw [Int.add_comm]
    split <;> split <;> first | rfl | simp_all

theorem sub_self (x : JS.Number) (h : x.isFinite = true) : sub x x = zero := by
  cases x with
  | nan | infinity => contradiction
  | finite s m =>
    cases s <;> simp [sub, neg, add, signed, Int.add_left_neg, Int.add_right_neg]
    all_goals rfl

end JS.Number
