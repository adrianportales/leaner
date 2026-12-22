import Leaner.Script.Syntax

namespace Leaner.Script

inductive Kind where
  | console | log | dot | lparen | rparen | plus | star | semi | eof
  | number (n : Nat)
  deriving Repr, DecidableEq

structure Token where
  kind : Kind
  span : Span
  lineBreakBefore : Bool
  deriving Repr, DecidableEq

private def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
private def word (c : UInt8) : Bool :=
  digit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 36

private def identifierOrNumber (s : Span) (first : UInt8) (tail : List UInt8) :
    Except Diagnostic Kind := do
  let bytes := first :: tail
  if digit first then
    unless bytes.all digit && bytes.length ≤ 9 && (first != 48 || tail.isEmpty) do
      throw ⟨.unsupported, s, "expected a decimal integer of one to nine digits without leading zeros"⟩
    return .number (bytes.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
  if bytes = "console".toUTF8.data.toList then return .console
  if bytes = "log".toUTF8.data.toList then return .log
  throw ⟨.unsupported, s, "only console.log is available"⟩

private def punctuator (s : Span) (c : UInt8) (rest : List UInt8) : Except Diagnostic Kind := do
  if c == 46 && digit (rest.headD 0) then
    throw ⟨.unsupported, s, "fractional literal"⟩
  if (c == 42 || c == 43) && rest.head? == some c then
    throw ⟨.unsupported, ⟨s.start, s.stop + 1⟩, "operator outside the arithmetic grammar"⟩
  match c.toNat with
  | 40 => return .lparen
  | 41 => return .rparen
  | 42 => return .star
  | 43 => return .plus
  | 46 => return .dot
  | 59 => return .semi
  | _ =>
    if c ≥ 128 && (String.utf8DecodeChar? (c :: rest.take 3).toByteArray 0).isNone then
      throw ⟨.invalidUTF8, s, "invalid byte sequence"⟩
    if c < 32 || c == 127 then throw ⟨.syntaxError, s, "invalid control character"⟩
    throw ⟨.unsupported, s, "token outside the arithmetic grammar"⟩

-- Each step consumes at least one byte. The final token locates EOF even
-- for truncated calls with trailing whitespace.
private def scan : Nat → Nat → List UInt8 → List Token → Bool → Except Diagnostic (List Token)
  | 0, pos, _, _, _ => .error ⟨.limit, ⟨pos, pos⟩, "scanner budget"⟩
  | _ + 1, pos, [], acc, br => .ok ((Token.mk .eof ⟨pos, pos⟩ br :: acc).reverse)
  | fuel + 1, pos, c :: rest, acc, br => do
    if c == 32 || (9 ≤ c && c ≤ 13) then
      scan fuel (pos + 1) rest acc (br || c == 10 || c == 13)
    else if word c then
      let (tail, remaining) := rest.span word
      let span := Span.mk pos (pos + 1 + tail.length)
      if digit c && remaining.head? == some 46 then
        throw ⟨.unsupported, span, "fractional literal"⟩
      let kind ← identifierOrNumber span c tail
      scan fuel span.stop remaining (⟨kind, span, br⟩ :: acc) false
    else
      let span := Span.mk pos (pos + 1)
      let kind ← punctuator span c rest
      scan fuel span.stop rest (⟨kind, span, br⟩ :: acc) false

def tokenize (bytes : List UInt8) : Except Diagnostic (List Token) :=
  if bytes.length > maxBytes then
    .error ⟨.limit, ⟨maxBytes, maxBytes + 1⟩, "script exceeds 4096 bytes"⟩
  else scan (bytes.length + 1) 0 bytes [] false

end Leaner.Script
