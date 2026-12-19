import Leaner.Source.Syntax

/-!
# Byte witnesses for one strict ECMAScript module form

The module goal is fixed (ECMA-262 2025, ParseModule). This grammar admits
only the indicated ASCII identifiers, one space between words, and exactly
the LF layout below. In particular, the ReturnStatement production has no
line terminator before its expression. The use in the Logical NOT expression
must resolve to the sole parameter. No escapes, comments or implicit semicolons
are admitted. Rejection says only that the witness is outside this profile.
-/

namespace Leaner.Source

/-- This layout fixes every token's byte offset given the two identifiers. -/
def moduleText (name parameter : String) : String :=
  "export function " ++ name ++ "(" ++ parameter ++ ") {\n    return !" ++ parameter ++ ";\n}\n"

/-- A derivation consumes the entire input and binds the use by construction.
The two finite name sets exclude reserved words and strict-mode binding errors. -/
inductive Parses : List UInt8 → Module → Prop where
  | exportNot (name parameter : String)
      (functionName : name = "negate" ∨ name = "flip")
      (binder : parameter = "value" ∨ parameter = "x") :
      Parses (moduleText name parameter).toUTF8.data.toList ⟨name, parameter, parameter⟩

/-- Check a proposed tree against actual bytes. The operand is supplied
independently and cannot be silently replaced with the parameter. -/
def check (bytes : List UInt8) (m : Module) : Bool :=
  decide ((m.name = "negate" ∨ m.name = "flip") ∧
          (m.parameter = "value" ∨ m.parameter = "x") ∧
          m.operand = m.parameter ∧
          bytes = (moduleText m.name m.parameter).toUTF8.data.toList)

variable {bytes : List UInt8} {m : Module}

theorem check_sound (h : check bytes m = true) : Parses bytes m := by
  cases m with
  | mk name parameter operand =>
    unfold check at h
    obtain ⟨hn, hp, ho, hb⟩ := of_decide_eq_true h
    change operand = parameter at ho
    subst operand
    rw [hb]
    exact .exportNot name parameter hn hp

theorem check_complete (h : Parses bytes m) : check bytes m = true := by
  cases h with
  | exportNot _ _ hn hp => exact decide_eq_true ⟨hn, hp, rfl, rfl⟩

theorem Parses.bound (h : Parses bytes m) : m.operand = m.parameter := by
  cases h
  rfl

/-- Every admitted byte sequence is an exact UTF-8 encoding. -/
theorem Parses.encoded (h : Parses bytes m) :
    bytes = (moduleText m.name m.parameter).toUTF8.data.toList := by
  cases h
  rfl

private theorem unique_of_eq {other : Module} {bs : List UInt8}
    (h : Parses bytes m) (h' : Parses bs other) (eq : bytes = bs) : m = other := by
  cases h with
  | exportNot _ _ hn hp =>
    cases h' with
    | exportNot _ _ hn' hp' =>
      rcases hn with rfl | rfl <;> rcases hp with rfl | rfl <;>
        rcases hn' with rfl | rfl <;> rcases hp' with rfl | rfl <;>
          first | rfl | exact absurd eq (by decide)

theorem check_unique {other : Module} (h : check bytes m = true)
    (h' : check bytes other = true) : m = other :=
  unique_of_eq (check_sound h) (check_sound h') rfl

private def fixture : Module := ⟨"negate", "value", "value"⟩

example : check "export function negate(value) {\n    return !value;\n}\n".toUTF8.data.toList
    fixture = true := by decide

example : check "export function flip(x) {\n    return !x;\n}\n".toUTF8.data.toList
    ⟨"flip", "x", "x"⟩ = true := by decide

-- Even with the original bytes, a forged operand must fail the scope check.
example : check "export function negate(value) {\n    return !value;\n}\n".toUTF8.data.toList
    ⟨"negate", "value", "x"⟩ = false := by decide

example : check "export function negate(value) {\n    return ~value;\n}\n".toUTF8.data.toList
    fixture = false := by decide

example : check "export function negate(value) {\n    return !value; 0;\n}\n".toUTF8.data.toList
    fixture = false := by decide

example : check "export function negate(x) {\n    return !value;\n}\n".toUTF8.data.toList
    ⟨"negate", "x", "value"⟩ = false := by decide

example : check "export function negate(value) {\n    return\n!value;\n}\n".toUTF8.data.toList
    fixture = false := by decide

example : check "export function negate(value) {\n    return !value;\n}\nexport {};\n".toUTF8.data.toList
    fixture = false := by decide

end Leaner.Source
