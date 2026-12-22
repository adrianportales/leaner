import Lemma.Script.Syntax
import Lemma.Source.Heap.Regexp.Unicode

/-! ECMA-262 §12.2, §12.7. Keep byte positions separate from decoded
code points. Share the Unicode 16 property tables with the RegExp parser. -/
namespace Lemma.Script.Characters
open Lemma.Source.Heap.Regex.Unicode

def decode (pos : Nat) (c : UInt8) (rest : List UInt8) : Except Diagnostic Char := do
  if c < 128 then return Char.ofNat c.toNat
  let some ch := String.utf8DecodeChar? (c :: rest.take 3).toByteArray 0
    | throw ⟨.invalidUTF8, ⟨pos, pos + 1⟩, "invalid byte sequence"⟩
  return ch

-- Line terminators are handled separately because they affect parsing.
def whiteSpace (n : Nat) : Bool :=
  n == 9 || n == 11 || n == 12 || n == 32 || n == 0xa0 || n == 0xfeff ||
  n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200a) || n == 0x202f || n == 0x205f || n == 0x3000

def hex (c : UInt8) : Nat :=
  if 48 ≤ c && c ≤ 57 then c.toNat - 48
  else if 65 ≤ c && c ≤ 70 then c.toNat - 55
  else if 97 ≤ c && c ≤ 102 then c.toNat - 87
  else 16

/-- Read the bytes after a backslash. Width includes the backslash.
UnicodeEscapeSequence denotes a single code point, even for a surrogate. -/
def unicodeEscape (pos : Nat) (xs : List UInt8) :
    Except Diagnostic (Nat × Nat × List UInt8) := do
  let bad := Diagnostic.mk .syntaxError ⟨pos, pos + 1⟩ "invalid Unicode escape"
  match xs with
  | 117 :: 123 :: tail =>
    let (digits, 125 :: rest) := tail.span (fun c => hex c < 16) | throw bad
    if digits.isEmpty then throw bad
    let n := digits.foldl (fun v c => min 0x110000 (16 * v + hex c)) 0
    if n > 0x10ffff then throw bad
    return (n, digits.length + 4, rest)
  | 117 :: a :: b :: c :: d :: rest =>
    unless [a,b,c,d].all (fun x => hex x < 16) do throw bad
    return (4096 * hex a + 256 * hex b + 16 * hex c + hex d, 6, rest)
  | _ => throw bad

structure NameToken where
  name : String
  escaped : Bool
  stop : Nat
  rest : List UInt8

-- A literal delimiter ends an identifier. An escape for that same
-- delimiter is an early error, never a new token or a comment marker.
def identifier : Nat → Nat → List UInt8 → List Char → Bool → Except Diagnostic NameToken
  | 0, pos, _, _, _ => .error ⟨.limit, ⟨pos, pos⟩, "identifier scan limit"⟩
  | fuel + 1, pos, xs, rev, escaped => do
    let c :: rest := xs | return ⟨String.mk rev.reverse, escaped, pos, xs⟩
    let valid := if rev.isEmpty then identifierStart else identifierPart
    if c == 92 then
      let (n, width, tail) ← unicodeEscape pos rest
      unless valid n do
        throw ⟨.syntaxError, ⟨pos, pos + width⟩, "invalid escaped identifier character"⟩
      identifier fuel (pos + width) tail (Char.ofNat n :: rev) true
    else
      let ch ← decode pos c rest
      if !valid ch.toNat then return ⟨String.mk rev.reverse, escaped, pos, xs⟩
      identifier fuel (pos + ch.utf8Size) (rest.drop (ch.utf8Size - 1)) (ch :: rev) escaped

end Lemma.Script.Characters
