import Leaner.Source.Heap.Scalar

/-!
RegExp.escape (§22.2.5.1) operates on code points. Replacement templates
(§22.1.3.19.1) operate on UTF-16 code units. The template scanner returns
at each named group so a getter can change the next substitution or throw.
-/
namespace Leaner.Source.Heap.RegexObjects

private def hex (n : Nat) : UInt16 :=
  let digit := n % 16
  (if digit < 10 then 48 + digit else 87 + digit).toUInt16

private def hexEscape (n : Nat) : Units :=
  if n ≤ 255 then [92, 120, hex (n / 16), hex n]
  else [92, 117, hex (n / 4096), hex (n / 256), hex (n / 16), hex n]

private def encode (first : Bool) (c : Nat) : Units :=
  if c > 65535 then
    [(0xd800 + (c - 65536) / 1024).toUInt16, (0xdc00 + (c - 65536) % 1024).toUInt16]
  else if first && (Regex.Unicode.digit c || Regex.Unicode.asciiLetter c) then hexEscape c
  else if [94, 36, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124, 47].contains c then
    [92, c.toUInt16]
  else match c with
    | 9 => [92, 116]
    | 10 => [92, 110]
    | 11 => [92, 118]
    | 12 => [92, 102]
    | 13 => [92, 114]
    | _ =>
      if [44, 45, 61, 60, 62, 35, 38, 33, 37, 58, 59, 64, 126, 39, 96, 34].contains c ||
          StringNumeric.isSpace c.toUInt16 || (0xd800 ≤ c && c < 0xe000) then hexEscape c
      else [c.toUInt16]

def escape (input : Units) : Units :=
  ((Regexp.decode input []).foldl (fun acc c => (encode acc.isEmpty c).reverseAux acc)
    ([] : Units)).reverse

private structure Template where
  matched : Units
  input : Units
  position : Nat
  captures : Array (Option Units)

private inductive Scan where
  | done (result : Units)
  | group (key tail reversed : Units)

private def digit (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

-- Consume a second digit only if the pair denotes an existing group.
-- $01 denotes group 1, while $00 and an out-of-range $n remain literal.
private def numeric (t : Template) (c : UInt16) (rest out : Units) : Units × Bool := Id.run do
  let first := c.toNat - 48
  if let d :: _ := rest then
    let both := 10 * first + (d.toNat - 48)
    if digit d && both > 0 && both ≤ t.captures.size then
      return ((t.captures[both - 1]?.join.getD []).reverseAux out, true)
  if first > 0 && first ≤ t.captures.size then
    return ((t.captures[first - 1]?.join.getD []).reverseAux out, false)
  else return (c :: 36 :: out, false)

-- The arguments after the template are whether a closing '>' is still
-- possible, the unconsumed template, and the output in reverse order.
private def scan (t : Template) : Bool → Units → Units → Scan
  | _, [], out => .done out.reverse
  | named, c :: rest, out =>
    if c != 36 then scan t named rest (c :: out)
    else match rest with
      | 36 :: xs => scan t named xs (36 :: out)
      | 38 :: xs => scan t named xs (t.matched.reverseAux out)
      | 96 :: xs => scan t named xs ((t.input.take t.position).reverseAux out)
      | 39 :: xs => scan t named xs ((t.input.drop (t.position + t.matched.length)).reverseAux out)
      | 60 :: xs =>
        if named then
          let (key, ending) := xs.span (· != 62)
          match ending with
          | _ :: tail => .group key tail out
          | [] => scan t false xs (60 :: 36 :: out)
        else scan t false xs (60 :: 36 :: out)
      | d :: tail =>
        if digit d then
          let (next, consume) := numeric t d tail out
          if consume then
            match tail with
            | _ :: xs => scan t named xs next
            | [] => .done next.reverse
          else scan t named tail next
        else scan t named tail (d :: 36 :: out)
      | [] => .done (36 :: out).reverse

/-- A null named-captures value fails ToObject even for a literal template.
Every successful named reference consumes at least three code units. -/
def getSubstitution (matched input : Units) (position : Nat) (captures : List (Option Units))
    (named : Val) (template : Units) : Eval Units := do
  let t : Template := ⟨matched, input, position, captures.toArray⟩
  let groups ← if named == .undefined then pure none else some <$> toObject named
  let mut rest := template
  let mut out := []
  for _ in steps (template.length + 1) do
    match scan t groups.isSome rest out with
    | .done result => return result
    | .group key tail rev =>
      let some id := groups | block "missing named capture object"
      let v ← getKey id (.str key)
      out ← if v == .undefined then pure rev else do pure ((← toUnits v).reverseAux rev)
      rest := tail
  block "substitution scan bound"

example : escape (utf16 "a/b-z.\n🚀") = utf16 "\\x61\\/b\\x2dz\\.\\n🚀" := by decide +kernel
example : escape [0xd800, 0, 0x2028, 0xdfff] =
    utf16 "\\ud800" ++ [0] ++ utf16 "\\u2028\\udfff" := by decide +kernel

example (c : Context) :
    getSubstitution (utf16 "b") (utf16 "abc") 1 [some (utf16 "x"), none] .undefined
      (utf16 "$&$$$`$'$01$10$2$9$<x>") c =
      .ok (utf16 "b$acxx0$9$<x>") c := rfl

/-- Repeated references to a group perform separate observable reads,
and the second read starts in the world returned by the first. -/
theorem repeated_named_reads (id : Nat) (a b c : Context) (value : Units) :
    ∃ k l, getSubstitution [] [] 0 [] (.obj id) (utf16 "$<x>$<x>") a =
      .suspend (.get id (.name "x") (.obj id)) a k ∧
      k (.ok (.value .undefined)) b = .suspend (.get id (.name "x") (.obj id)) b l ∧
      l (.ok (.value (.string value))) c = .ok value c := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  change Progress.ok ((value.reverseAux []).reverse) c = _
  simp [List.reverseAux_eq]

end Leaner.Source.Heap.RegexObjects
