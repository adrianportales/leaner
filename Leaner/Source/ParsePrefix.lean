import Leaner.Source.Operators

/-!
ECMA-262 2025 §§19.2.4–5 and 21.1.2.12–13. The global functions and
their Number aliases use the same intrinsics. Only the prefix matters.
All recognized digits, signs and whitespace are BMP code points, so
matching UTF-16 units also handles lone surrogates without replacement.
-/
namespace Leaner.Source.ParsePrefix

private abbrev Units := List UInt16

private def sign : Units → Bool × Units
  | 43 :: rest => (false, rest)
  | 45 :: rest => (true, rest)
  | rest => (false, rest)

private def decimal (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

/-- Consume the exponent only if it has at least one digit after the
optional sign. An incomplete exponent leaves the mantissa intact. -/
private def afterExponent (suffix : Units) : Units :=
  match suffix with
  | 69 :: rest | 101 :: rest =>
    let (_, body) := sign rest
    match body with
    | c :: _ => if decimal c then body.dropWhile decimal else suffix
    | [] => suffix
  | _ => suffix

private def ascii (s : String) : Units := s.toList.map (fun c => c.toNat.toUInt16)

private def floating (s : Units) : JS.Number :=
  let input := s.dropWhile StringNumeric.isSpace
  let (neg, body) := sign input
  if (ascii "Infinity").isPrefixOf body then .infinity neg
  else
    let (whole, rest) := body.span decimal
    let (fraction, tail) := match rest with
      | 46 :: xs => xs.span decimal
      | _ => ([], rest)
    if whole.isEmpty && fraction.isEmpty then .nan
    else
      let suffix := afterExponent tail
      StringNumeric.toNumber (input.take (input.length - suffix.length))

def parseFloat (value : Value) : Except Fault Value :=
  .ok (.number (floating value.text))

/-- Return 36 for a non-digit, outside every permitted radix. -/
private def digit (c : UInt16) : Nat :=
  if decimal c then c.toNat - 48
  else if 65 ≤ c && c ≤ 90 then c.toNat - 65 + 10
  else if 97 ≤ c && c ≤ 122 then c.toNat - 97 + 10
  else 36

/-- A valid digit has already been consumed. Once the accumulator
reaches 2^1024, no further digits can change the infinite result. -/
private def accumulate (base : Nat) : Units → Nat → Nat
  | [], n => n
  | c :: rest, n =>
    let d := digit c
    if d ≥ base || n ≥ 2^1024 then n
    else accumulate base rest (n * base + d)

private def integer (s : Units) (radix : Int) : JS.Number :=
  if radix ≠ 0 ∧ (radix < 2 ∨ radix > 36) then .nan
  else
    let (neg, body) := sign (s.dropWhile StringNumeric.isSpace)
    let base := if radix = 0 then 10 else radix.toNat
    let (base, digits) := match body with
      | 48 :: 88 :: rest | 48 :: 120 :: rest =>
        if radix = 0 ∨ radix = 16 then (16, rest) else (base, body)
      | _ => (base, body)
    match digits with
    | [] => .nan
    | c :: rest =>
      let d := digit c
      if d ≥ base then .nan
      else .roundUnits neg (accumulate base rest d * JS.Number.scale) 1

/-- Preserve every significant digit through one nearest-even rounding.
§19.2.5 also permits dropping decimal digits past the twentieth and
implementation approximations in bases other than 2, 4, 8, 10, 16, 32. -/
def parseInt (value radix : Value) : Except Fault Value := do
  let text := value.text
  let .number r ← unary .plus radix | throw .typeError
  return .number (integer text r.toInt32)

theorem bigint_radix (v : Value) (r : Int) :
    parseInt v (.bigint r) = .error .typeError := rfl

theorem invalid_radix (v : Value) (r : JS.Number)
    (h : r.toInt32 ≠ 0 ∧ (r.toInt32 < 2 ∨ r.toInt32 > 36)) :
    parseInt v (.number r) = .ok (.number .nan) := by
  change Except.ok (ε := Fault) (.number (integer v.text r.toInt32) : Value) = _
  rw [integer, if_pos h]

theorem default_radix (v : Value) (r : JS.Number) (h : r.toInt32 = 0) :
    parseInt v (.number r) = parseInt v .undefined := by
  change Except.ok (ε := Fault) (.number (integer v.text r.toInt32) : Value) = _
  rw [h]
  rfl

example : (parseFloat (.string (ascii "-.125e+2xyz"))).toOption =
    some (.number (.ofBits 0xc029000000000000)) := by decide +kernel
example : (parseFloat (.string (ascii "1e+"))).toOption =
    some (.number (.ofNat 1)) := by decide +kernel
example : (parseFloat (.string (ascii ".e1"))).toOption =
    some (.number .nan) := by decide +kernel
example : (parseFloat (.string (ascii "-Infinitytail"))).toOption =
    some (.number .negInf) := by decide +kernel
example : (parseFloat (.string (ascii "0x12"))).toOption =
    some (.number .zero) := by decide +kernel
example : (parseFloat (.string [0xfeff, 45, 48, 0xd800])).toOption =
    some (.number .negZero) := by decide +kernel
example : (parseFloat (.bigint 9007199254740993)).toOption =
    some (.number (.ofBits 0x4340000000000000)) := by decide +kernel
example : (parseInt (.string (ascii "-0X0g")) .undefined).toOption =
    some (.number .negZero) := by decide +kernel
example : (parseInt (.string (ascii "0X")) .undefined).toOption =
    some (.number .nan) := by decide +kernel
example : (parseInt (.string (ascii "0x10")) (.number (.ofNat 10))).toOption =
    some (.number .zero) := by decide +kernel
example : (parseInt (.string (ascii "zZ!")) (.number (.ofNat 36))).toOption =
    some (.number (.ofNat 1295)) := by decide +kernel
example : (parseInt (.string (ascii "11")) (.number (.ofNat 4294967298))).toOption =
    some (.number (.ofNat 3)) := by decide +kernel

-- Exact base-3 value 618970019642690136413661653 rounds to 2^89.
-- Node 22.16.0 exercises the permitted approximation and returns its predecessor.
example : (parseInt (.string (ascii "101122101210001100022222220212111112111021120200111200212!"))
    (.number (.ofNat 3))).toOption =
    some (.number (.ofBits 0x4580000000000000)) := by decide +kernel

end Leaner.Source.ParsePrefix
