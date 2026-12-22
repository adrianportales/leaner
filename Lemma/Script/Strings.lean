import Lemma.Script.Characters

/-! ECMAScript §12.9.4. The source is UTF-8. A String value is a sequence
of UTF-16 code units, so escapes can denote isolated surrogates. -/
namespace Lemma.Script.Strings
open Characters

structure Literal where
  units : List UInt16
  escaped : Bool
  stop : Nat
  rest : List UInt8

private def pushPoint (n : Nat) (rev : List UInt16) : List UInt16 :=
  if n < 65536 then n.toUInt16 :: rev
  else (0xdc00 + (n - 65536) % 1024).toUInt16 ::
    (0xd800 + (n - 65536) / 1024).toUInt16 :: rev

private def escape (pos : Nat) (xs : List UInt8) :
    Except Diagnostic (Option Nat × Nat × List UInt8) := do
  let bad := Diagnostic.mk .syntaxError ⟨pos, pos + 1⟩ "invalid string escape"
  let c :: rest := xs | throw bad
  if c == 117 then
    let (n, width, tail) ← unicodeEscape pos xs
    return (some n, width, tail)
  if c == 120 then
    let a :: b :: tail := rest | throw bad
    if hex a ≥ 16 || hex b ≥ 16 then throw bad
    return (some (16 * hex a + hex b), 4, tail)
  if c == 48 && !(rest.head?.any fun d => 48 ≤ d && d ≤ 57) then
    return (some 0, 2, rest)
  if 48 ≤ c && c ≤ 57 then
    throw ⟨.unsupported, ⟨pos, pos + 2⟩, "legacy decimal or octal escape"⟩
  if c == 13 && rest.head? == some 10 then return (none, 3, rest.drop 1)
  let ch ← decode (pos + 1) c rest
  let value := match ch.toNat with
    | 10 | 13 | 0x2028 | 0x2029 => none
    | 98 => some 8
    | 102 => some 12
    | 110 => some 10
    | 114 => some 13
    | 116 => some 9
    | 118 => some 11
    | n => some n
  return (value, 1 + ch.utf8Size, rest.drop (ch.utf8Size - 1))

-- Track whether the raw spelling contained escapes. Only an unescaped
-- directive can enable strict mode.
def literal (quote : UInt8) (start : Nat) :
    Nat → Nat → List UInt8 → List UInt16 → Bool → Except Diagnostic Literal
  | 0, pos, _, _, _ => .error ⟨.limit, ⟨pos, pos⟩, "string scan limit"⟩
  | _ + 1, pos, [], _, _ =>
    .error ⟨.syntaxError, ⟨start, pos⟩, "unterminated string literal"⟩
  | fuel + 1, pos, c :: rest, rev, escaped => do
    if c == quote then return ⟨rev.reverse, escaped, pos + 1, rest⟩
    if c == 10 || c == 13 then
      throw ⟨.syntaxError, ⟨pos, pos + 1⟩, "line break in string literal"⟩
    if c == 92 then
      let (value, width, tail) ← escape pos rest
      let rev := match value with
        | some n => pushPoint n rev
        | none => rev
      literal quote start fuel (pos + width) tail rev true
    else
      let ch ← decode pos c rest
      literal quote start fuel (pos + ch.utf8Size) (rest.drop (ch.utf8Size - 1))
        (pushPoint ch.toNat rev) escaped

private def chars : List UInt16 → List Char → List Char
  | [], rev => rev.reverse
  | u :: rest, rev =>
    let v := rest.headD 0
    if 0xd800 ≤ u && u ≤ 0xdbff && 0xdc00 ≤ v && v ≤ 0xdfff then
      match rest with
      | _ :: tail =>
        let n := 65536 + (u.toNat - 0xd800) * 1024 + (v.toNat - 0xdc00)
        chars tail (Char.ofNat n :: rev)
      | [] => ('�' :: rev).reverse
    else if 0xd800 ≤ u && u ≤ 0xdfff then chars rest ('�' :: rev)
    else chars rest (Char.ofNat u.toNat :: rev)

/-- Replace unpaired surrogates only when encoding a value for the host. -/
def display (units : List UInt16) : String := String.mk (chars units [])

end Lemma.Script.Strings
