import Leaner.Source.Operators

/-!
Primitive toString methods. Use ECMA-262 2025 §6.1.6.1.20's recommended
nearest choice among shortest round-tripping Number spellings. In some
radices this can differ from the approximation returned by an engine.
-/
namespace Leaner.Source.Radix

open JS.Number

private abbrev Units := List UInt16

/-- Digits 0–9, a–z. Each step divides by at least two. The initial
magnitude plus one suffices as a structural bound even for zero. -/
private def encode (base : Nat) : Nat → Nat → Units → Units
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let r := n % base
    let d := (if r < 10 then 48 + r else 87 + r).toUInt16
    let q := n / base
    if q = 0 then d :: acc else encode base fuel q (d :: acc)

private def digits (base n : Nat) : Units := encode base (n + 1) n []

private def signedText (negative : Bool) (s : Units) : Units :=
  if negative then 45 :: s else s

/-- Floor of the base-b logarithm on positive integers below b^(2^k).
Eleven steps cover every binary64 exponent including subnormals. -/
private def order (base : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let step := 2^k
    let limit := base^step
    if n ≥ limit then order base k (n / limit) + step else order base k n

/-- Choose e with b^e ≤ n / scale < b^(e+1). For values less than one
use (scale - 1) / n to get the strict reciprocal bound, including when
the reciprocal is exactly a power of the radix. -/
private def exponent (base n : Nat) : Int :=
  if n ≥ scale then order base 11 (n / scale)
  else -((order base 11 ((scale - 1) / n) : Int) + 1)

private def coefficient (base m : Nat) : Nat × Int :=
  let x := units m
  let e := exponent base x
  let factor := base^(-e).toNat
  let denominator := scale * base^e.toNat
  let below := (x - units (m - 1)) * factor
  let above := (units (m + 1) - x) * factor
  -- After 54 refinements the relative error is at most 2⁻⁵⁵,
  -- smaller than either relative half-gap for binary64.
  let (s, power) := NumberText.shortest base (m % 2 == 0) denominator 54
    (x * factor) below above e
  if s == base then (1, power + 1) else (s, power)

private def magnitude (base m : Nat) : Units :=
  let (s, e) := coefficient base m
  let ds := digits base s
  if e ≥ 0 then ds ++ List.replicate e.toNat 48
  else
    let point := (ds.length : Int) + e
    if point ≤ 0 then [48, 46] ++ List.replicate point.natAbs 48 ++ ds
    else ds.take point.toNat ++ 46 :: ds.drop point.toNat

private def numeric (base : Nat) (v : Value) : Units :=
  if base = 10 then v.text
  else match v with
    | .bigint i => signedText (decide (i < 0)) (digits base i.natAbs)
    | .number (.finite negative m) =>
      if m.val = 0 then [48] else signedText negative (magnitude base m.val)
    | _ => v.text

/-- Number and BigInt convert the radix with ToIntegerOrInfinity. Infinity
and NaN both fail the permitted range test since truncInt maps them to
zero. The primitive String and Boolean methods ignore extra arguments. -/
def apply (receiver first : Value) : Except Fault Value := do
  match receiver with
  | .null | .undefined => throw .typeError
  | .bool _ | .string _ => return .string receiver.text
  | .number _ | .bigint _ =>
    if first == .undefined then return .string receiver.text
    let .number r ← unary .plus first | throw .typeError
    let b := r.truncInt
    if b < 2 || b > 36 then throw .rangeError
    return .string (numeric b.toNat receiver)

theorem omitted (receiver : Value) (h : receiver.nullish = false) :
    apply receiver .undefined = .ok (.string receiver.text) := by
  cases receiver <;> first | rfl | contradiction

theorem bigint_radix (x : JS.Number) (y r : Int) :
    apply (.number x) (.bigint r) = .error .typeError ∧
    apply (.bigint y) (.bigint r) = .error .typeError := ⟨rfl, rfl⟩

theorem ignored_radix (s : List UInt16) (b : Bool) (r : Value) :
    apply (.string s) r = .ok (.string s) ∧
    apply (.bool b) r = .ok (.string (Value.bool b).text) := ⟨rfl, rfl⟩

private theorem zero_digits (base : Nat) (s : Bool) :
    numeric base (.number (.finite s 0)) = [48] := by
  unfold numeric
  split <;> rfl

theorem signed_zero (r : Value) :
    apply (.number negZero) r = apply (.number zero) r := by
  have zero_text (s : Bool) : (Value.number (.finite s 0)).text = [48] := rfl
  simp only [apply, negZero, zero, zero_digits, zero_text]

private def ascii (s : String) : Value :=
  .string (s.toList.map (fun c => c.toNat.toUInt16))

example : (apply (.bigint (-1295)) (.number (.ofNat 36))).toOption =
    some (ascii "-zz") := by decide +kernel
example : (apply (.bigint (2^80 + 1)) (ascii "0x10")).toOption =
    some (ascii "100000000000000000001") := by decide +kernel
example : (apply (.number (.ofBits 0xc02b800000000000)) (.number (.ofNat 2))).toOption =
    some (ascii "-1101.11") := by decide +kernel
example : (apply (.number (.ofBits 1)) (.number (.ofNat 2))).toOption =
    some (.string ([48, 46] ++ List.replicate 1073 48 ++ [49])) := by decide +kernel
example : (apply (.number .negInf) (.number (.ofNat 4))).toOption =
    some (ascii "-Infinity") := by decide +kernel
example : apply (.number .nan) .null = .error .rangeError := rfl
example : apply (.bigint 1) (.number .posInf) = .error .rangeError := rfl
example : apply .null .undefined = .error .typeError := rfl

-- Node 22.16.0 prints "0.124972497249725" in base 12, which rounds
-- back to the next binary64 value. Preserve the exact round trip here.
example : (apply (.number (.ofBits 0x3fb999999999999a)) (.number (.ofNat 12))).toOption =
    some (ascii "0.124972497249724b") := by decide +kernel

-- Exact fraction denoted by 0.124972497249724b in base 12.
example : roundUnits false (18488425889503643 * scale) (12^16) =
    ofBits 0x3fb999999999999a := by decide +kernel

-- Exact fraction denoted by 0.124972497249725 in base 12.
example : roundUnits false (1540702157458637 * scale) (12^15) =
    ofBits 0x3fb999999999999b := by decide +kernel

end Leaner.Source.Radix
