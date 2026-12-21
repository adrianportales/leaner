import Leaner.Source.Power

/-!
ECMA-262 2025 §21.3.2, elementary Math operations after ToNumber.
The caller coerces *all* arguments before calling hypot. All arithmetic
reduces in the kernel. Transcendental results use the implementation
approximation allowed by the specification.

Power.Fixed computes logarithms and reduced exponentials in 2⁻²⁵⁶ units.
The following analytic estimates concern those series and range reduction
before binary64 rounding. They are separate from the Lean proofs below.
Up to 1076 multiples of ln 2 each cost fewer than 16 fixed-point units.
This puts the absolute error of lnAbs below 2⁻²⁴⁰ and the relative error
of the exponential used by fromExp below 2⁻²³⁸.

For 0 < |x| ≤ 2⁻⁵⁶, expm1, log1p, sinh, tanh, asinh and atanh return x.
Their Taylor correction is less than |x|² and thus less than half a
spacing. Elsewhere cancellation can cost about 56 bits. The
remaining precision is ample for binary64 but does not guarantee correct
rounding arbitrarily close to a midpoint.
-/
namespace Leaner.Source.Elementary

open JS.Number Power.Fixed

private def ratio (negative : Bool) (n d : Nat) : JS.Number :=
  roundUnits negative (n * scale) d

private def tiny (n : Nat) : Bool := decide (n ≤ pow2 (1074 - 56))

private def lnAbs (n : Nat) := logMagnitude n (topBit 12 n)

private def logarithm (base : Nat) : JS.Number → JS.Number
  | .nan | .infinity true => .nan
  | .infinity false => posInf
  | .finite s m =>
    if m.val = 0 then negInf
    else if s then .nan
    else
      let n := units m.val
      if n = scale then zero else ratio (decide (n < scale)) (lnAbs n) base

def log := logarithm unit
def log2 := logarithm ln2
def log10 := logarithm (lnAbs (10 * scale))

/-- Add 1 in exact subnormal units, never in rounded binary64. -/
def log1p : JS.Number → JS.Number
  | .infinity true => .nan
  | .finite s m =>
    let n := units m.val
    if tiny n then .finite s m
    else if s && n > scale then .nan
    else if s && n == scale then negInf
    else ratio s (lnAbs (if s then scale - n else scale + n)) unit
  | x => x

private inductive Kind where
  | exp | expm1 | sinh | cosh | tanh

private def atInfinity (k : Kind) (s : Bool) : JS.Number :=
  match k with
  | .exp => if s then zero else posInf
  | .expm1 => if s then ofInt (-1) else posInf
  | .sinh => .infinity s
  | .cosh => posInf
  | .tanh => if s then ofInt (-1) else ofNat 1

/-- Given E = e/unit approximating exp(|x|), combine E, 1/E and 1 as
exact integer ratios. Even cosh and sinh near their overflow boundaries
need only one rounding. In particular E need not fit in binary64. -/
private def fromExp (k : Kind) (s : Bool) (e : Nat) : JS.Number :=
  match k with
  | .exp => if s then ratio false unit e else ratio false e unit
  | .expm1 => ratio s (e - unit) (if s then e else unit)
  | .sinh => ratio s (e * e - unit * unit) (2 * e * unit)
  | .cosh => ratio false (e * e + unit * unit) (2 * e * unit)
  | .tanh => ratio s (e * e - unit * unit) (e * e + unit * unit)

private def exponential (k : Kind) : JS.Number → JS.Number
  | .nan => .nan
  | .infinity s => atInfinity k s
  | .finite s m =>
    let n := units m.val
    if tiny n then
      match k with
      | .exp | .cosh => ofNat 1
      | _ => .finite s m
    else
      let x := n * unit / scale
      let shift := x / ln2
      -- Past 2^1075 even the reciprocal rounds to zero.
      if shift ≥ 1076 then atInfinity k s
      else fromExp k s (expRemainder (x % ln2) <<< shift)

def exp := exponential .exp
def expm1 := exponential .expm1
def sinh := exponential .sinh
def cosh := exponential .cosh
def tanh := exponential .tanh

private def search (n d : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | b + 1, lo =>
    let mid := lo + 2^b
    search n d b (if mid^d ≤ n then mid else lo)

private theorem search_bounds (n d bits lo : Nat)
    (lower : lo^d ≤ n) (upper : n < (lo + 2^bits)^d) :
    let r := search n d bits lo
    r^d ≤ n ∧ n < (r + 1)^d := by
  induction bits generalizing lo with
  | zero => exact ⟨lower, upper⟩
  | succ b ih =>
    rw [search]
    split
    · rename_i h
      rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc] at upper
      exact ih _ h upper
    · rename_i h
      exact ih lo lower (Nat.lt_of_not_ge h)

-- Integer Newton iteration speeds up the large roots needed by asinh
-- and acosh. Its result is always checked before use.
private def refine (n d : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
    let next := ((d - 1) * r + n / r^(d - 1)) / d
    if next ≥ r then r else refine n d fuel next

/-- Integer d-th root when the floor is below 2^bits. -/
def floorRoot (n d bits : Nat) : Nat :=
  let r := refine n d 14 (pow2 bits)
  if r^d ≤ n ∧ n < (r + 1)^d then r else search n d bits 0

theorem floorRoot_bounds (n d bits : Nat) (hd : 0 < d) (fits : n < (2^bits)^d) :
    let r := floorRoot n d bits
    r^d ≤ n ∧ n < (r + 1)^d := by
  simp only [floorRoot]
  split
  · assumption
  · exact search_bounds n d bits 0 (by simp [Nat.zero_pow hd]) (by simpa using fits)

/-- For degree 2 or 3, the input is the exact radicand in the
corresponding power of subnormal units. Locate the binary64 floor on
the result's grid, then compare the original radicand to the exact
midpoint raised to the same degree. -/
private def roundedRoot (d n : Nat) : Nat :=
  let step := pow2 (topBit 13 n / d - 52)
  let lower := floorRoot (n / step^d) d 53
  let boundary := ((2 * lower + 1) * step)^d
  let scaled := n <<< d
  let up := scaled > boundary || (scaled == boundary && lower % 2 == 1)
  (if up then lower + 1 else lower) * step

def cbrt : JS.Number → JS.Number
  | .finite s m =>
    if m.val = 0 then .finite s m
    else roundUnits s (roundedRoot 3 (units m.val * scale * scale)) 1
  | x => x

private def infinite : JS.Number → Bool
  | .infinity _ => true
  | _ => false

private def square : JS.Number → Nat
  | .finite _ m => (units m.val)^2
  | _ => 0

/-- Infinity takes precedence over NaN. Sum the exact squares, even
for subnormals, with overflow checked once on the entire sum. -/
def hypot (xs : List JS.Number) : JS.Number :=
  if xs.any infinite then posInf
  else if xs.any isNaN then .nan
  else
    let n := xs.foldl (fun total x => total + square x) 0
    if n = 0 then zero
    else if n ≥ pow2 (2 * 2098) then posInf
    else roundUnits false (roundedRoot 2 n) 1

/-- ln(x + sqrt(x² ± 1)) for positive x. Taking the integer root in
subnormal units introduces less than 2⁻¹⁰⁷⁴ absolute error. The argument
of ln is at least 1 and can exceed the largest binary64. -/
private def inverseHyperbolic (negative plus : Bool) (n : Nat) : JS.Number :=
  let radicand := if plus then n * n + scale * scale else n * n - scale * scale
  let r := floorRoot radicand 2 (topBit 13 radicand / 2 + 1)
  ratio negative (lnAbs (n + r)) unit

def asinh : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    if tiny n then .finite s m else inverseHyperbolic s true n
  | x => x

def acosh : JS.Number → JS.Number
  | .nan | .infinity true => .nan
  | .infinity false => posInf
  | .finite s m =>
    let n := units m.val
    if s || n < scale then .nan
    else if n = scale then zero else inverseHyperbolic false false n

def atanh : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    if tiny n then .finite s m
    else if n > scale then .nan
    else if n = scale then .infinity s
    else ratio s (lnAbs (scale + n) + lnAbs (scale - n)) (2 * unit)
  | _ => .nan

/-- The integer root on a grid brackets the original radicand even if
division by the grid's spacing discarded a nonzero remainder. -/
theorem grid_bounds (n d step : Nat) (hd : 0 < d) (hs : 0 < step)
    (fits : n < (2^53)^d * step^d) :
    let r := floorRoot (n / step^d) d 53
    r^d * step^d ≤ n ∧ n < (r + 1)^d * step^d := by
  have pos := Nat.pow_pos hs (n := d)
  have bounds := floorRoot_bounds (n / step^d) d 53 hd ((Nat.div_lt_iff_lt_mul pos).mpr fits)
  exact ⟨(Nat.le_div_iff_mul_le pos).mp bounds.1, (Nat.div_lt_iff_lt_mul pos).mp bounds.2⟩

theorem hypot_infinite (xs : List JS.Number) (s : Bool) (h : .infinity s ∈ xs) :
    hypot xs = posInf := by
  have found : xs.any infinite = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
  rw [hypot, if_pos found]

/-- Exact accumulation makes the result invariant under permutations,
including when the list contains both NaN and infinity. -/
theorem hypot_permutation {xs ys : List JS.Number} (h : xs.Perm ys) :
    hypot xs = hypot ys := by
  have any (p : JS.Number → Bool) : xs.any p = ys.any p := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, h.mem_iff]
  have sums := h.foldl_eq' (f := fun total x => total + square x)
    (fun x _ y _ z => Nat.add_right_comm z (square x) (square y)) 0
  simp only [hypot, any, sums]

theorem cbrt_neg (x : JS.Number) : cbrt x.neg = (cbrt x).neg := by
  have negRound (s : Bool) (n : Nat) :
      roundUnits (!s) n 1 = (roundUnits s n 1).neg := by
    simp only [roundUnits]
    split <;> rfl
  cases x with
  | finite s m =>
    rw [neg, cbrt, cbrt]
    split
    · rfl
    · rw [negRound]
  | _ => rfl

/-- The entire interval |x| ≤ 2⁻⁵⁶, including all subnormals, uses
identity or constant results without reducing a transcendental series. -/
theorem near_zero (s : Bool) (m : Fin 0x7ff0000000000000)
    (h : units m.val ≤ pow2 (1074 - 56)) :
    let x := JS.Number.finite s m
    expm1 x = x ∧ log1p x = x ∧ sinh x = x ∧ tanh x = x ∧ asinh x = x ∧ atanh x = x ∧
      exp x = ofNat 1 ∧ cosh x = ofNat 1 := by
  have small : tiny (units m.val) = true := decide_eq_true h
  simp only [expm1, sinh, tanh, exp, cosh, exponential, log1p, asinh, atanh,
    small, if_true, and_self]

theorem signed_zero (s : Bool) :
    let z := JS.Number.finite s 0
    expm1 z = z ∧ log1p z = z ∧ cbrt z = z ∧ sinh z = z ∧
    tanh z = z ∧ asinh z = z ∧ atanh z = z := by
  cases s <;> decide +kernel

theorem log_zero (s : Bool) :
    let z := JS.Number.finite s 0
    log z = negInf ∧ log2 z = negInf ∧ log10 z = negInf := by
  cases s <;> decide +kernel

end Leaner.Source.Elementary
