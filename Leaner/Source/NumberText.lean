import Leaner.Runtime.Number

/-!
Decimal Number::toString (ECMA-262 2025 §6.1.6.1.20), with the recommended
nearest, ties-to-even choice of shortest decimal. All distances are exact
integer ratios. Neither floating point formatting nor a host parser is used.
-/

namespace Leaner.Source.NumberText

open JS.Number

/-- Decimal order of a positive integer below 10^(2^k). Multiplying a
positive finite binary64 by 10^324 puts its order between 0 and 632. -/
def order : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let step := 2^k
    let limit := 10^step
    if n ≥ limit then order k (n / limit) + step else order k n

/-- At each precision, n / d is the exact value expressed in units of
base^e. Only its floor and ceiling can be nearest round-trip candidates.
Test the distances against the two half-gaps separately because they
can differ at powers of two. A midpoint belongs to the even binary64.
The caller supplies enough refinements for the chosen base. -/
def shortest (base : Nat) (even : Bool) (d : Nat) : Nat → Nat → Nat → Nat → Int → Nat × Int
  | 0, n, _, _, e => (roundEven n d, e)
  | fuel + 1, n, below, above, e =>
    let rem := n % d
    let fits := fun delta gap => delta * 2 < gap || (even && delta * 2 == gap)
    let down := fits rem below
    let up := fits (d - rem) above
    if down && up then (roundEven n d, e)
    else if down then (n / d, e)
    else if up then (n / d + 1, e)
    else shortest base even d fuel (base * n) (base * below) (base * above) (e - 1)

/-- Shortest decimal significand and power of ten for a nonzero finite
binary64 magnitude. Shared with toExponential when digits are omitted. -/
def digits (m : Nat) : Nat × Int :=
  let x := units m
  let factor := 10^324
  let n := x * factor
  let k := order 10 (n / scale)
  let below := (x - units (m - 1)) * factor
  -- units also gives the hypothetical next value 2^1024 at the overflow edge.
  let above := (units (m + 1) - x) * factor
  let (s, e) := shortest 10 (m % 2 == 0) (scale * 10^k) 16 n below above (k - 324 : Int)
  -- Carry across a power of ten in the first step, e.g. 1e-6.
  if s == 10 then (1, e + 1) else (s, e)

private def zeros (k : Nat) : String := String.mk (List.replicate k '0')

private def format (s : Nat) (e : Int) : String :=
  let text := toString s
  let point := (text.length : Int) + e
  if 0 < point ∧ point ≤ 21 then
    if e ≥ 0 then text ++ zeros e.toNat
    else text.take point.toNat ++ "." ++ text.drop point.toNat
  else if -6 < point ∧ point ≤ 0 then "0." ++ zeros point.natAbs ++ text
  else
    let coeff := if text.length == 1 then text else text.take 1 ++ "." ++ text.drop 1
    let exponent := point - 1
    coeff ++ (if exponent ≥ 0 then "e+" else "e-") ++ toString exponent.natAbs

/-- Render a Number for string concatenation and decimal conversions.
Both zero signs have the same spelling. -/
def render : JS.Number → String
  | .nan => "NaN"
  | .infinity true => "-Infinity"
  | .infinity false => "Infinity"
  | .finite neg m =>
    if m.val = 0 then "0"
    else
      let (s, e) := digits m.val
      (if neg then "-" else "") ++ format s e

example : render negZero = "0" := rfl
example : render .nan = "NaN" := rfl
example : render negInf = "-Infinity" := rfl
example : render (ofBits 0x3e7ad7f29abcaf48) = "1e-7" := by decide +kernel
example : render (ofBits 0xbeb0c6f7a0b5ed8d) = "-0.000001" := by decide +kernel
example : render (ofBits 0x4415af1d78b58c40) = "100000000000000000000" := by decide +kernel
example : render (ofBits 0x444b1ae4d6e2ef50) = "1e+21" := by decide +kernel
-- Both decimal neighbors round back, so select the even significand.
example : render (ofBits 0x42e0000000000004) = "140737488355328.12" := by decide +kernel
example : render (ofBits 0x42effffffffffffc) = "281474976710655.88" := by decide +kernel
-- Here the closer decimal is below the lower midpoint. Only the upper fits.
example : render (ofBits 0x0060000000000000) = "7.120236347223045e-307" := by decide +kernel
example : render (ofBits 1) = "5e-324" := by decide +kernel
example : render (ofBits 0x7fefffffffffffff) = "1.7976931348623157e+308" := by decide +kernel

end Leaner.Source.NumberText
