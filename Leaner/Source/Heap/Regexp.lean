import Leaner.Source.Heap.Regexp.Parser
import Leaner.Source.Heap.Regexp.Exec

/-!
Heap-facing RegExp semantics over UTF-16. The caller performs observable
coercions and slot mutations. A limit result requires the caller to report
inconclusive execution and avoid publishing an answer.
-/
namespace Leaner.Source.Heap.Regex

private def check (source flags : String) (input : Units) (index : Nat) : Option Result :=
  (parse (utf16 source) (utf16 flags)).toOption.map (fun p => exec p input index)

-- Repeating a disjunction clears the previous iteration's unused group.
example : check "(?:(?<x>a)|(?<x>b))+\\k<x>" "dg" (utf16 "abb") 0 =
    some (.hit ⟨⟨0, 3⟩, [none, some ⟨1, 2⟩], [(utf16 "x", some ⟨1, 2⟩)]⟩ 3) := by decide +kernel

-- Lookbehind matches right to left. Captures retain source order.
example : check "(?<=([ab]+)([bc]+))$" "" (utf16 "abc") 9 =
    some (.hit ⟨⟨3, 3⟩, [some ⟨0, 1⟩, some ⟨1, 3⟩], []⟩ 9) := by decide +kernel

-- A successful lookahead is atomic, even if a shorter capture would permit a match.
example : check "^(?=(a+))a*b\\1" "" (utf16 "aaba") 0 = some (.miss 0) := by decide +kernel

example : check "(?:|a)*?b" "y" (utf16 "ab") 0 =
    some (.hit ⟨⟨0, 2⟩, [], []⟩ 2) := by decide +kernel

example : check "(?i:a)?a" "y" (utf16 "aA") 1 = some (.miss 0) := by decide +kernel

example : check "(\\p{Letter}+)" "ug" (utf16 "Α𐐀") 0 =
    some (.hit ⟨⟨0, 3⟩, [some ⟨0, 3⟩], []⟩ 3) := by decide +kernel

example : check "[\\q{a|ab|abc}]c" "v" (utf16 "abc") 0 =
    some (.hit ⟨⟨0, 3⟩, [], []⟩ 0) := by decide +kernel

example : check "[[a-z]--[b-z]]" "iv" (utf16 "A") 0 =
    some (.hit ⟨⟨0, 1⟩, [], []⟩ 0) := by decide +kernel

example : check "\\B" "u" (utf16 "a😀") 0 =
    some (.hit ⟨⟨3, 3⟩, [], []⟩ 0) := by decide +kernel

example : check "\\p{Cs}" "u" [0xd800] 0 =
    some (.hit ⟨⟨0, 1⟩, [], []⟩ 0) := by decide +kernel

example : parse (utf16 "(?<x>(?<x>a)|b)") [] = .error .syntax := rfl
example : parse (utf16 "[^\\q{ab}]") (utf16 "v") = .error .syntax := rfl
example : parse (utf16 "\\8") (utf16 "u") = .error .syntax := rfl

example : ((parse (utf16 "(a+)+z") []).toOption.map fun p =>
    execWith 12 p (utf16 "aaaa") 0) = some .limit := by decide +kernel

end Leaner.Source.Heap.Regex
