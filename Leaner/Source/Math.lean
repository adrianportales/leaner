import Leaner.Runtime.Number

/-!
Selected Math operations on Number arguments (ECMA-262 2025 §21.3.2).
The caller performs ToNumber in source order. These functions do not
model property lookup or replacement of the intrinsic functions.
-/
namespace Leaner.Source.Math

open JS.Number

def abs : JS.Number → JS.Number
  | .nan => .nan
  | .infinity _ => posInf
  | .finite _ m => .finite false m

def sign (x : JS.Number) : JS.Number :=
  if x.isNaN || x.isZero then x
  else if x.signBit then ofInt (-1) else ofInt 1

/-- Integral values and nonfinite inputs are fixed points. Otherwise,
round the magnitude using the exact remainder in subnormal units.
Passing the original sign to roundUnits also preserves negative zero
when a negative fraction rounds to zero. -/
private def integral (bump : Bool → Nat → Bool) : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    let r := n % scale
    if r = 0 then .finite s m
    else
      let q := n / scale
      roundUnits s ((if bump s r then q + 1 else q) * scale) 1
  | x => x

def floor := integral (fun negative _ => negative)
def ceil := integral (fun negative _ => !negative)
def trunc := integral (fun _ _ => false)

/-- Exact half-integers round towards positive infinity. Adding 0.5 in
binary64 first would introduce an extra rounding near each midpoint. -/
def round := integral (fun negative r =>
  decide (2 * r > scale) || (2 * r == scale && !negative))

/-- Five steps of topBit cover all 32 bits. -/
def clz32 (x : JS.Number) : JS.Number :=
  ofNat (if x.toUint32 = 0 then 32 else 31 - topBit 5 x.toUint32)

/-- Multiply the two Uint32 residues as integers, reduce to 32 bits
and interpret the low word as signed before conversion to Number. -/
def imul (x y : JS.Number) : JS.Number :=
  ofInt (BitVec.ofNat 32 (x.toUint32 * y.toUint32)).toInt

/-- The binary extrema propagate NaN. Zero ties prefer +0 for max and
-0 for min. The initial values for variadic folds are -∞ and +∞. -/
def max (x y : JS.Number) : JS.Number :=
  if x.isNaN || y.isNaN then .nan
  else if x.lt y || (x.isZero && y.isZero && x.signBit) then y else x

def min (x y : JS.Number) : JS.Number := (max x.neg y.neg).neg

@[simp] theorem abs_abs (x : JS.Number) : abs (abs x) = abs x := by
  cases x <;> rfl

@[simp] theorem abs_neg (x : JS.Number) : abs x.neg = abs x := by
  cases x <;> rfl

theorem integral_fixed (x : JS.Number) (h : x.isInteger = true) :
    floor x = x ∧ ceil x = x ∧ trunc x = x ∧ round x = x := by
  cases x with
  | finite s m =>
    simp only [isInteger, beq_iff_eq] at h
    simp [floor, ceil, trunc, round, integral, h]
  | _ => contradiction

private theorem neg_rounded (s : Bool) (n : Nat) :
    roundUnits (!s) n 1 = (roundUnits s n 1).neg := by
  simp only [roundUnits]
  split <;> rfl

theorem ceil_neg (x : JS.Number) : ceil x.neg = (floor x).neg := by
  cases x with
  | finite s m =>
    unfold ceil floor
    rw [neg, integral, integral]
    simp only [Bool.not_not]
    split
    · rfl
    · apply neg_rounded
  | _ => rfl

/-- Every input in [-0.5, 0) rounds to negative zero, including the tie. -/
theorem round_negative_half (m : Fin 0x7ff0000000000000)
    (pos : 0 < units m.val) (h : 2 * units m.val ≤ scale) :
    round (.finite true m) = negZero := by
  have lt : units m.val < scale := by omega
  have small : units m.val / scale = 0 := Nat.div_eq_of_lt lt
  unfold round
  rw [integral, Nat.mod_eq_of_lt lt, if_neg (Nat.ne_of_gt pos), small]
  simp only [Nat.not_lt.mpr h, decide_false, Bool.not_true, Bool.and_false, Bool.or_self]
  rfl

theorem clz32_range (x : JS.Number) :
    ∃ n : Nat, clz32 x = ofNat n ∧ n ≤ 32 ∧ (n = 32 ↔ x.toUint32 = 0) := by
  unfold clz32
  by_cases h : x.toUint32 = 0
  · rw [if_pos h]
    exact ⟨32, rfl, Nat.le_refl _, iff_of_true rfl h⟩
  · rw [if_neg h]
    have lt : 31 - topBit 5 x.toUint32 < 32 :=
      Nat.lt_succ_of_le (Nat.sub_le _ _)
    exact ⟨_, rfl, Nat.le_of_lt lt, iff_of_false (Nat.ne_of_lt lt) h⟩

theorem imul_mod (x y : JS.Number) :
    imul x y = ofInt ((↑(x.toUint32 * y.toUint32) : Int).bmod (2^32)) := by
  rw [imul, BitVec.toInt_ofNat]

theorem imul_comm (x y : JS.Number) : imul x y = imul y x := by
  simp only [imul, Nat.mul_comm x.toUint32 y.toUint32]

@[simp] theorem max_self (x : JS.Number) : max x x = x := by
  cases x <;> simp [max, isNaN]

@[simp] theorem min_self (x : JS.Number) : min x x = x := by
  rw [min, max_self]
  cases x <;> simp [neg]

example : max negZero zero = zero ∧ min zero negZero = negZero := by decide +kernel
example : abs negZero = zero ∧ sign negZero = negZero := by decide +kernel
example : floor negInf = negInf ∧ ceil posInf = posInf := by decide +kernel
example : ceil (ofBits 0x8000000000000001) = negZero := by decide +kernel
example : floor (ofBits 0x8000000000000001) = ofInt (-1) := by decide +kernel
example : trunc (ofBits 0xbfefffffffffffff) = negZero := by decide +kernel
example : round (ofBits 0x3fdfffffffffffff) = zero := by decide +kernel
example : round (ofBits 0xbfe0000000000000) = negZero := by decide +kernel
example : round (ofBits 0xbfe0000000000001) = ofInt (-1) := by decide +kernel
example : clz32 .nan = ofNat 32 := by decide +kernel
example : clz32 (ofInt (-1)) = zero := by decide +kernel
example : imul (ofNat 0xffffffff) (ofNat 0xffffffff) = ofNat 1 := by decide +kernel

end Leaner.Source.Math
