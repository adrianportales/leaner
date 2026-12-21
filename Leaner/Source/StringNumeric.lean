import Leaner.Runtime.Number

/-!
ECMA-262 2025 §§7.1.4.1 and 7.1.14. Parse UTF-16 code units directly.
All matching characters are in the BMP. Surrogates are never replaced
or elided. Decimal conversion chooses nearest-even rounding of the exact
value, including where RoundMVResult permits implementation choices.
-/
namespace Leaner.Source.StringNumeric

private abbrev Units := List UInt16

/-- WhiteSpace and LineTerminator (§§12.2–12.3), including U+FEFF. -/
def isSpace (c : UInt16) : Bool :=
  (9 ≤ c && c ≤ 13) || c == 0x20 || c == 0xa0 || c == 0x1680 ||
    (0x2000 ≤ c && c ≤ 0x200a) || c == 0x2028 || c == 0x2029 ||
    c == 0x202f || c == 0x205f || c == 0x3000 || c == 0xfeff

private def trim (s : Units) : Units :=
  ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

private def sign : Units → Bool × Units
  | 43 :: xs => (false, xs)
  | 45 :: xs => (true, xs)
  | xs => (false, xs)

/-- Unsigned 0b, 0o and 0x prefixes, in either letter case. -/
private def radix : Units → Option (Nat × Units)
  | 48 :: 66 :: xs | 48 :: 98 :: xs => some (2, xs)
  | 48 :: 79 :: xs | 48 :: 111 :: xs => some (8, xs)
  | 48 :: 88 :: xs | 48 :: 120 :: xs => some (16, xs)
  | _ => none

private def decimalDigit (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

/-- ASCII 0–9, A–F or a–f. The sentinel 16 is outside every base used here. -/
private def digit (c : UInt16) : Nat :=
  if decimalDigit c then c.toNat - 48
  else if 65 ≤ c && c ≤ 70 then c.toNat - 65 + 10
  else if 97 ≤ c && c ≤ 102 then c.toNat - 97 + 10
  else 16

/-- At least one digit, no separators. Saturation limits arithmetic
while continuing to validate every digit. BigInt uses no bound. -/
private def digits (base : Nat) (s : Units) (bound : Option Nat := none) : Option Nat := do
  guard (!s.isEmpty)
  s.foldlM (fun n c => do
    let d := digit c
    guard (d < base)
    let value := n * base + d
    return match bound with
      | none => value
      | some limit => min limit value) 0

/-- Invalid integer strings give none. Only decimal integers allow a sign. -/
def toBigInt (s : List UInt16) : Option Int := do
  let s := trim s
  if s.isEmpty then return 0
  if let some (base, body) := radix s then return Int.ofNat (← digits base body)
  let (neg, body) := sign s
  return JS.Number.signed neg (← digits 10 body)

private def exponent (bound : Nat) : Units → Option Int
  | [] => some 0
  | 69 :: xs | 101 :: xs => do
    let (neg, body) := sign xs
    return JS.Number.signed neg (← digits 10 body (some bound))
  | _ => none

private def coefficient (s : Units) : Nat :=
  s.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

/-- Convert a decimal coefficient times 10^power. Every binary64 rounding
midpoint is a multiple of 2⁻¹⁰⁷⁵, hence of 10⁻¹⁰⁷⁵. Past that decimal
place only the presence of a nonzero tail matters. Retain one extra
digit for that fact so even a long mantissa uses bounded arithmetic. -/
private def rounded (neg : Bool) (digits : Units) (power : Int) : JS.Number :=
  let significant := digits.dropWhile (· == 48)
  let order := (significant.length : Int) + power - 1
  if significant.isEmpty || order < -324 then .finite neg 0
  else if order > 308 then .infinity neg
  else if power < -1075 then
    let (front, tail) := significant.splitAt (order + 1076).toNat
    let sticky := if tail.any (· != 48) then 1 else 0
    .roundUnits neg ((10 * coefficient front + sticky) * JS.Number.scale) (10 ^ 1076)
  else
    .roundUnits neg (coefficient significant * JS.Number.scale * 10 ^ power.toNat)
      (10 ^ (-power).toNat)

private def ascii (s : String) : Units := s.toList.map (fun c => c.toNat.toUInt16)

private def parseNumber (s : Units) : Option JS.Number := do
  if s.isEmpty then return .zero
  if let some (base, body) := radix s then
    -- The first power of two beyond binary64's finite range suffices.
    return .ofNat (← digits base body (some (2 ^ 1024)))
  let (neg, body) := sign s
  if body == ascii "Infinity" then return .infinity neg
  let (whole, rest) := body.span decimalDigit
  let (fraction, suffix) := match rest with
    | 46 :: xs => xs.span decimalDigit
    | _ => ([], rest)
  guard (!whole.isEmpty || !fraction.isEmpty)
  -- A larger absolute exponent guarantees overflow or underflow for any
  -- nonzero mantissa of this length, even after moving the decimal point.
  let e ← exponent (whole.length + fraction.length + 325) suffix
  return rounded neg (whole ++ fraction) (e - (fraction.length : Int))

/-- Invalid numeric strings give NaN. Preserve the sign of zero and underflow. -/
def toNumber (s : List UInt16) : JS.Number := (parseNumber (trim s)).getD .nan

theorem whitespace_only (s : List UInt16) (h : ∀ c ∈ s, isSpace c = true) :
    toNumber s = .zero ∧ toBigInt s = some 0 := by
  have empty : s.dropWhile isSpace = [] := by
    induction s with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at h
      simp [List.dropWhile, h.1, ih h.2]
  have ht : trim s = [] := by simp [trim, empty]
  unfold toNumber toBigInt
  rw [ht]
  exact ⟨rfl, rfl⟩

example : toNumber [0xfeff, 45, 48, 0x3000] = .negZero := by decide +kernel
example : toNumber [0x85, 48] = .nan := by decide +kernel
example : toNumber [49, 0xd800] = .nan := by decide +kernel
example : toNumber (ascii "-Infinity") = .negInf := by decide +kernel
example : toNumber (ascii "-.25e1") = .ofBits 0xc004000000000000 := by decide +kernel
example : toNumber (ascii "1.E+2") = .ofNat 100 := by decide +kernel
example : toNumber (ascii "0x1f") = .ofNat 31 := by decide +kernel
example : toNumber (ascii "-0x1f") = .nan := by decide +kernel
example : toNumber (ascii ".") = .nan := by decide +kernel
example : toNumber (ascii "0_0") = .nan := by decide +kernel
example : toNumber (ascii "1e+") = .nan := by decide +kernel
example : toNumber (ascii "-1e-9999999") = .negZero := by decide +kernel
example : toNumber (ascii "1e9999999") = .posInf := by decide +kernel
example : toNumber (ascii "1e9999999n") = .nan := by decide +kernel
example : toNumber (ascii "9007199254740993") = .ofBits 0x4340000000000000 := by decide +kernel
example : toNumber (ascii "2.4703282292062327e-324") = .zero := by decide +kernel
example : toNumber (ascii "2.4703282292062328e-324") = .ofBits 1 := by decide +kernel
example : toNumber (ascii "1.7976931348623157e308") = .ofBits 0x7fefffffffffffff := by decide +kernel
example : toNumber (ascii "1.7976931348623159e308") = .posInf := by decide +kernel
example : toBigInt (ascii "  -009007199254740993\t") = some (-9007199254740993) := rfl
example : toBigInt (ascii "0B101") = some 5 := rfl
example : toBigInt (ascii "0o77") = some 63 := rfl
example : toBigInt (ascii "+0x1") = none := rfl
example : toBigInt (ascii "0x") = none := rfl
example : toBigInt (ascii "0o8") = none := rfl
example : toBigInt (ascii "1e0") = none := rfl
example : toBigInt (ascii "1n") = none := rfl
example : toBigInt (ascii "1.0") = none := rfl

end Leaner.Source.StringNumeric
