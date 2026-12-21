import Leaner.Source.Elementary

/-!
ECMA-262 2025 §21.3.2 after ToNumber. Angles are in radians. These
implementation approximations use integer arithmetic throughout.
The error estimates below are analytic and separate from the Lean
proofs. They do not establish correct rounding at every midpoint.
-/
namespace Leaner.Source.Trig

open JS.Number Power.Fixed

-- Check the cached constant with Machin's formula
-- π/2 = 8 atan(1/5) - 2 atan(1/239), evaluating the alternating series
-- in Horner order with 64 extra fractional bits. Each omitted tail is
-- smaller than 2⁻²³⁶⁸. Two truncated divisions per step, attenuation
-- ≤ 1/25 and the final division by q cost fewer than three units per
-- series, so 32 units cover the combined error.
private def inverseSeries (q : Nat) : Nat → Nat → Nat
  | 0, acc => acc / q
  | i + 1, acc =>
    inverseSeries q i (pow2 2368 / (2 * i + 1) - acc / (q * q))

private def machin := 8 * inverseSeries 5 512 0 - 2 * inverseSeries 239 160 0

private def wideHalfPi : Nat :=
  [0x1921fb54442d18469898cc51701b839a252049c1114cf98e804177d4c76273644,
   0xa29410f31c6809bbdf2a33679a748636605614dbe4be286e9fc26adadaa3848b,
   0xc90b6aecc4bcfd8de89885d34c6fdad617feb96de80d6fdbdc70d7f6b5133f4b,
   0x5d3e4822f8963fcc9250cca3d9c8b67b8400f97142c77e0b31b4906c38aba734,
   0xd22c7f51fa499ebf06caba47b9475b2c38c5e6ac410aa5773daa520ee12d2cda,
   0xce186a9c95793009e2e8d811943042f86520bc8c5c6d9c77c73cee58301d0c07,
   0x364f0745d80f451f6b8abbe0de98a593bc5797ed2ab02e30732a92f9d52ad5ca,
   0x2ba44c3131f40a202ae51cb51555885b5a662e1a08a0f46750aa4357be3974c9,
   0xd9f70a08b1b7de1515d4e2aeba0c18fb672e1f0b4dc3c98f57eb5d19b61267ae].foldl
    (fun high low => (high <<< 256) + low) 0

example : (machin - 32) >>> 64 = wideHalfPi ∧
    (machin + 32) >>> 64 = wideHalfPi := by decide +kernel

structure Reduction where
  multiple : Nat
  below : Bool
  distance : Nat

/-- Select the nearest multiple, resolving a halfway case down. -/
def reduce (x period : Nat) : Reduction :=
  let q := x / period
  let r := x % period
  if 2 * r > period then ⟨q + 1, true, period - r⟩ else ⟨q, false, r⟩

theorem reduce_spec (x period : Nat) (h : 0 < period) :
    let r := reduce x period
    2 * r.distance ≤ period ∧
      (if r.below then x + r.distance = period * r.multiple
       else x = period * r.multiple + r.distance) := by
  have decomp := Nat.div_add_mod x period
  have bound := Nat.le_of_lt (Nat.mod_lt x h)
  simp only [reduce]
  split
  · rename_i large
    simp only [if_true, Nat.mul_add, Nat.mul_one]
    have near : period - x % period ≤ x % period := by
      rw [Nat.sub_le_iff_le_add, ← Nat.two_mul]
      exact Nat.le_of_lt large
    constructor
    · rw [Nat.two_mul]
      exact Nat.le_trans (Nat.add_le_add_left near _) (Nat.le_of_eq (Nat.sub_add_cancel bound))
    · calc
        x + (period - x % period) =
            period * (x / period) + x % period + (period - x % period) := by rw [decomp]
        _ = period * (x / period) + period := by rw [Nat.add_assoc, Nat.add_sub_of_le bound]
  · rename_i small
    exact ⟨Nat.le_of_not_gt small, decomp.symm⟩

private def ratio (negative : Bool) (n d : Nat) : JS.Number :=
  if d = 0 then .infinity negative else roundUnits negative (n * scale) d

private def signedResult (negative : Bool) (x : JS.Number) : JS.Number :=
  if negative then x.neg else x

/-- Taylor polynomials in w = r² for cos(r) and sin(r)/r on [0, π/4].
The 28 steps retain degrees 56 and 57, respectively. Both alternating
tails are below 2⁻²⁵⁶. Each division truncates by less than one unit and
the multiplier of the previous error is at most (π/4)²/2 < 1/3. -/
private def circularSeries (w offset : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc =>
    let j := 2 * i + 1 + offset
    circularSeries w offset i (unit - w * acc / (unit * j * (j + 1)))

private structure Terms where
  sine : Nat
  cosine : Nat
  denominator : Nat

/-- For a remainder below 2⁻¹⁰⁰ keep all 2304 fractional bits. Replacing
sin r and cos r by r and 1 there costs less than r² in relative terms.
Otherwise, truncating r and r² to 256 fractional bits and evaluating
the polynomials costs less than 16 units in absolute terms. -/
private def terms (distance : Nat) : Terms :=
  if distance ≤ pow2 (2304 - 100) then ⟨distance, pow2 2304, pow2 2304⟩
  else
    let r := distance >>> (2304 - 256)
    let w := r * r / unit
    ⟨r * circularSeries w 1 28 unit / unit, circularSeries w 0 28 unit, unit⟩

private inductive Kind where
  | sin | cos | tan

/-- Expand the exact input from units of 2⁻¹⁰⁷⁴ to units of 2⁻²³⁰⁴.
Even at the largest finite binary64 the multiple of π/2 is below 2^1024,
so truncating π/2 introduces less than 2⁻¹²⁸⁰ radians of absolute error.
Use the signed remainder for the quadrant and divide for tan before
either component is rounded to binary64. -/
private def positive (k : Kind) (n : Nat) : JS.Number :=
  let a := reduce (n <<< (2304 - 1074)) wideHalfPi
  let t := terms a.distance
  let odd := a.multiple % 2 == 1
  let opposite := decide (a.multiple % 4 ≥ 2)
  let s := if odd then t.cosine else t.sine
  let c := if odd then t.sine else t.cosine
  let negSin := opposite != (!odd && a.below)
  let negCos := opposite != (odd && !a.below)
  match k with
  | .sin => ratio negSin s t.denominator
  | .cos => ratio negCos c t.denominator
  | .tan => ratio (negSin != negCos) s c

def sin : JS.Number → JS.Number
  | .finite s m => signedResult s (positive .sin (units m.val))
  | _ => .nan

def cos : JS.Number → JS.Number
  | .finite _ m => positive .cos (units m.val)
  | _ => .nan

def tan : JS.Number → JS.Number
  | .finite s m => signedResult s (positive .tan (units m.val))
  | _ => .nan

private def halfPi := wideHalfPi >>> (2304 - 256)
private def pi := 2 * halfPi
private def quarterPi := halfPi / 2

private def atanSeries (w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => atanSeries w i (unit / (2 * i + 1) - w * acc / unit)

/-- Reduce z = n/d in [0, 1] to at most 3/7 using
atan(z) = π/4 - atan((1-z)/(1+z)) above 2/5. With 110 terms the
alternating tail is at most (3/7)^221/221 < 2⁻²⁵⁶. Truncating z and
its square costs less than two units each. With ratio at most 9/49,
all division and range reduction errors stay below 16 units. -/
private def acute (n d : Nat) : Nat :=
  let complement := decide (5 * n > 2 * d)
  let z := if complement then (d - n) * unit / (d + n) else n * unit / d
  let a := if z = 0 then 0 else z * atanSeries (z * z / unit) 110 0 / unit
  if complement then quarterPi - a else a

private def angle (n : Nat) := ratio false n unit

private def horizontal (left : Bool) : JS.Number :=
  if left then angle pi else zero

/-- Upper half-plane angle, including the signed horizontal axes.
For 0 < y/x ≤ 2⁻¹⁰⁰ the relative linearization error is below 2⁻²⁰⁰.
If y/x is exactly a binary64 midpoint, atan(y/x) is on its lower side.
Subtract one integer numerator unit to encode that direction, changing
the ratio by at most 2⁻¹⁰⁷⁴ in relative terms. This also handles ratios
far below the smallest positive subnormal. -/
private def upper (left : Bool) (y x : Nat) : JS.Number :=
  if y = 0 then horizontal left
  else if x = 0 then angle halfPi
  else if !left && (y <<< 100) ≤ x then roundUnits false (y * scale - 1) x
  else
    let a := if y > x then halfPi - acute x y else acute y x
    angle (if left then pi - a else a)

/-- Preserve the sign of y even at zero. The signs of both infinities
select one of four diagonal angles. -/
def atan2 (y x : JS.Number) : JS.Number :=
  match y, x with
  | .nan, _ | _, .nan => .nan
  | .infinity s, .infinity t =>
    signedResult s (angle (if t then 3 * quarterPi else quarterPi))
  | .infinity s, .finite .. => signedResult s (angle halfPi)
  | .finite s _, .infinity t => signedResult s (horizontal t)
  | .finite s a, .finite t b => signedResult s (upper t (units a.val) (units b.val))

def atan (x : JS.Number) := atan2 x (ofNat 1)

/-- Compute sqrt(1-x²) directly from the exact radicand. Rounding down
in subnormal units introduces less than 2⁻¹⁰⁷⁴ absolute error. -/
private def adjacent (n : Nat) : Nat :=
  let d := scale * scale - n * n
  if d = 0 then 0 else Elementary.floorRoot d 2 (topBit 12 d / 2 + 1)

def asin : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    if n > scale then .nan
    else if n ≤ pow2 (1074 - 100) then .finite s m
    else signedResult s (upper false n (adjacent n))
  | _ => .nan

def acos : JS.Number → JS.Number
  | .finite s m =>
    let n := units m.val
    if n > scale then .nan else upper s (adjacent n) n
  | _ => .nan

private theorem signed_neg (s : Bool) (x : JS.Number) :
    signedResult (!s) x = (signedResult s x).neg := by
  cases s <;> cases x <;> simp [signedResult, neg]

theorem sin_neg (x : JS.Number) : sin x.neg = (sin x).neg := by
  cases x <;> first | rfl | exact signed_neg _ _

theorem cos_neg (x : JS.Number) : cos x.neg = cos x := by
  cases x <;> rfl

theorem tan_neg (x : JS.Number) : tan x.neg = (tan x).neg := by
  cases x <;> first | rfl | exact signed_neg _ _

theorem atan2_neg_y (y x : JS.Number) : atan2 y.neg x = (atan2 y x).neg := by
  cases y <;> cases x <;> first | rfl | exact signed_neg _ _

theorem atan_neg (x : JS.Number) : atan x.neg = (atan x).neg :=
  atan2_neg_y _ _

theorem asin_neg (x : JS.Number) : asin x.neg = (asin x).neg := by
  cases x with
  | finite s m =>
    simp only [neg, asin]
    split
    · rfl
    split
    · rfl
    · exact signed_neg _ _
  | _ => rfl

theorem atan2_horizontal (s t : Bool) (m : Fin 0x7ff0000000000000) :
    atan2 (.finite s 0) (.finite t m) =
      (if t then .finite s 0x400921fb54442d18 else .finite s 0) := by
  cases s <;> cases t <;> rfl

theorem atan2_vertical (s t : Bool) (m : Fin 0x7ff0000000000000)
    (h : units m.val ≠ 0) :
    atan2 (.finite s m) (.finite t 0) = .finite s 0x3ff921fb54442d18 := by
  rw [atan2, upper, if_neg h]
  cases s <;> rfl

theorem atan2_diagonal (s t : Bool) :
    atan2 (.infinity s) (.infinity t) =
      .finite s (if t then 0x4002d97c7f3321d2 else 0x3fe921fb54442d18) := by
  cases s <;> cases t <;> decide +kernel

theorem signed_zero (s : Bool) :
    let z := JS.Number.finite s 0
    sin z = z ∧ tan z = z ∧ asin z = z ∧ atan z = z ∧ cos z = ofNat 1 := by
  cases s <;> decide +kernel

end Leaner.Source.Trig
