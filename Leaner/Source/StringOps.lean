import Leaner.Source.Operators

/-!
String prototype methods for primitive receivers (ECMA-262 2025 §22.1.3).
All indices, lengths, searches and substrings use UTF-16 code units. Only
codePointAt and the well-formedness operations interpret surrogate pairs.
-/
namespace Leaner.Source

inductive StringOp where
  | charAt | charCodeAt | codePointAt | «at»
  | iteratorElement
  | slice | substring
  | indexOf | lastIndexOf | includes | startsWith | endsWith
  | trim | trimStart | trimEnd | isWellFormed | toWellFormed
  deriving Repr, DecidableEq

namespace StringOp

private abbrev Units := List UInt16

private def high (c : UInt16) : Bool := 0xd800 ≤ c && c ≤ 0xdbff
private def low (c : UInt16) : Bool := 0xdc00 ≤ c && c ≤ 0xdfff

/-- A valid pair consumes two code units. Otherwise replace only the
unpaired surrogate and reexamine the next unit in its own right. -/
def repair : List UInt16 → List UInt16
  | [] => []
  | [a] => [if high a || low a then 0xfffd else a]
  | a :: b :: rest =>
    if high a && low b then a :: b :: repair rest
    else (if high a || low a then 0xfffd else a) :: repair (b :: rest)

private def point (a : UInt16) (next : Option UInt16) : Nat :=
  match next with
  | some b =>
    if high a && low b then
      0x10000 + 1024 * (a.toNat - 0xd800) + (b.toNat - 0xdc00)
    else a.toNat
  | none => a.toNat

/-- ToIntegerOrInfinity for positions. An infinity beyond either end of
the string is observationally equivalent to a sentinel one unit beyond
its length. Only lastIndexOf treats NaN as positive infinity. -/
private def position (v : Value) (len : Nat) (last : Bool := false) : Except Fault Int := do
  let .number n ← unary .plus v | throw .typeError
  let beyond := (len : Int) + 1
  match n with
  | .infinity negative => return if negative then -beyond else beyond
  | .nan => return if last then beyond else 0
  | .finite .. => return n.truncInt

private def offset (i : Int) (len : Nat) : Int :=
  if i < 0 then len + i else i

private def clamp (i : Int) (len : Nat) : Nat := min i.toNat len

private def character (op : StringOp) (s : Units) (i : Int) : Value :=
  let idx := if op == .at then offset i s.length else i
  let unit := if idx < 0 then none else s[idx.toNat]?
  match op, unit with
  | .charAt, none => .string []
  | .charCodeAt, none => .number .nan
  | _, none => .undefined
  | .charCodeAt, some c => .number (.ofNat c.toNat)
  | .codePointAt, some c => .number (.ofNat (point c s[idx.toNat + 1]?))
  | _, some c => .string [c]

private def extract (op : StringOp) (s : Units) (first second : Value) : Except Fault Value := do
  let len := s.length
  let start ← position first len
  let stop ← if second == .undefined then pure (len : Int) else position second len
  let (a, b) :=
    if op == .slice then (clamp (offset start len) len, clamp (offset stop len) len)
    else (min (clamp start len) (clamp stop len), max (clamp start len) (clamp stop len))
  return .string ((s.drop a).take (b - a))

/-- Check the final boundary too, where the empty string matches. For
lastIndexOf remember the latest match including overlapping occurrences. -/
private def scan (needle : Units) (last : Bool) (limit : Nat) :
    Units → Nat → Option Nat → Option Nat
  | s, index, previous =>
    let found := if needle.isPrefixOf s then some index else previous
    if index ≥ limit || (!last && found.isSome) then found
    else match s with
      | [] => found
      | _ :: rest => scan needle last limit rest (index + 1) found

private def search (op : StringOp) (s : Units) (first second : Value) : Except Fault Value := do
  let needle := first.text
  let len := s.length
  let last := op == .lastIndexOf
  let pos ← if op == .endsWith && second == .undefined then pure (len : Int)
    else position second len last
  let i := clamp pos len
  if op == .startsWith then return .bool (needle.isPrefixOf (s.drop i))
  if op == .endsWith then return .bool (needle.isSuffixOf (s.take i))
  let found := if last then scan needle true i s 0 none
    else scan needle false len (s.drop i) i none
  if op == .includes then return .bool found.isSome
  return .number (match found with
    | none => .ofInt (-1)
    | some k => .ofNat k)

private def trimRight (s : Units) : Units := (s.reverse.dropWhile StringNumeric.isSpace).reverse

/-- Direct method lookup on a primitive with unmodified intrinsics. The
caller supplies undefined for omitted arguments and handles receiver
and argument evaluation. RegExp and object arguments are outside Value. -/
def apply (op : StringOp) (receiver first second : Value) : Except Fault Value := do
  let .string s := receiver | throw .typeError
  match op with
  | .charAt | .charCodeAt | .codePointAt | .at =>
    return character op s (← position first s.length)
  | .iteratorElement =>
    -- A string iterator advances over one code point or one unpaired unit.
    let i := (← position first s.length).toNat
    match s.drop i with
    | [] => return .undefined
    | a :: rest =>
      if let b :: _ := rest then
        if high a && low b then return .string [a, b]
      return .string [a]
  | .slice | .substring => extract op s first second
  | .indexOf | .lastIndexOf | .includes | .startsWith | .endsWith =>
    search op s first second
  | .trimStart => return .string (s.dropWhile StringNumeric.isSpace)
  | .trimEnd => return .string (trimRight s)
  | .trim => return .string (trimRight (s.dropWhile StringNumeric.isSpace))
  | .isWellFormed => return .bool (repair s == s)
  | .toWellFormed => return .string (repair s)

theorem repair_length (s : List UInt16) : (repair s).length = s.length := by
  induction s using repair.induct <;> rw [repair]
  all_goals first | rfl | split <;> simp_all

theorem nonstring (op : StringOp) (receiver first second : Value)
    (h : ∀ s, receiver ≠ .string s) :
    op.apply receiver first second = .error .typeError := by
  cases receiver <;> first | rfl | exact absurd rfl (h _)

private theorem repair_unit (a : UInt16) (s : Units) :
    let c := if high a || low a then (0xfffd : UInt16) else a
    repair (c :: s) = c :: repair s := by
  dsimp only
  by_cases h : (high a || low a) = true
  · rw [if_pos h]
    cases s <;> rfl
  · rw [if_neg h]
    have h₁ : high a = false := by
      cases ha : high a <;> simp_all
    cases s with
    | nil => simp only [repair, if_neg h]
    | cons b rest => rw [repair, if_neg (by simp [h₁]), if_neg h]

theorem repair_idempotent (s : List UInt16) : repair (repair s) = repair s := by
  induction s using repair.induct with
  | case1 => rfl
  | case2 a => rw [repair]; exact repair_unit a []
  | case3 a b rest pair ih => rw [repair, if_pos pair, repair, if_pos pair, ih]
  | case4 a b rest noPair ih =>
    rw [repair, if_neg noPair, repair_unit, ih]

theorem repaired_isWellFormed (s : List UInt16) :
    apply .isWellFormed (.string (repair s)) .undefined .undefined = .ok (.bool true) := by
  change Except.ok (ε := Fault) (Value.bool (repair (repair s) == repair s)) = _
  rw [repair_idempotent]
  simp

-- UTF-16 indexing versus full code points, including lone surrogates.
example : apply .charAt (.string [0xd83d, 0xde00]) .undefined .undefined =
    .ok (.string [0xd83d]) := by rfl
example : apply .codePointAt (.string [0xd83d, 0xde00]) .undefined .undefined =
    .ok (.number (.ofNat 0x1f600)) := by rfl
example : apply .at (.string [0xd83d, 0xde00]) (.number (.ofInt (-1))) .undefined =
    .ok (.string [0xde00]) := by rfl
example : apply .toWellFormed (.string [0xd800, 0xd801, 0xdc00, 0xdfff]) .undefined .undefined =
    .ok (.string [0xfffd, 0xd801, 0xdc00, 0xfffd]) := by rfl

-- A final empty match, overlapping matches and argument conversion.
example : apply .indexOf (.string [1]) (.string []) (.number .posInf) =
    .ok (.number (.ofNat 1)) := by rfl
example : apply .lastIndexOf (.string [1, 1, 1]) (.string [1, 1]) (.number .nan) =
    .ok (.number (.ofNat 1)) := by rfl
example : apply .includes (.string []) (.string []) (.bigint 0) = .error .typeError := by rfl
example : apply .substring (.string [1, 2]) (.number .posInf) (.number .zero) =
    .ok (.string [1, 2]) := by rfl
example : apply .slice (.string [1, 2]) (.number .posInf) (.number .zero) =
    .ok (.string []) := by rfl
example : apply .trim (.string [0xfeff, 0x85, 0x2028]) .undefined .undefined =
    .ok (.string [0x85]) := by rfl

end StringOp
end Leaner.Source
