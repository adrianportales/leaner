import Lemma.Script.Syntax

namespace Lemma.Script

inductive Kind where
  | lbrace | rbrace | console | log | dot | lparen | rparen | plus | star | semi | eof
  | number (n : Nat)
  | functionKw | returnKw | bang
  | boolean (b : Bool)
  | ident (name : String)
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
  let name := String.mk (bytes.map fun b => Char.ofNat b.toNat)
  match name with
  | "function" => return .functionKw
  | "return" => return .returnKw
  | "true" => return .boolean true
  | "false" => return .boolean false
  | _ =>
    if ["await", "break", "case", "catch", "class", "const", "continue", "debugger",
        "default", "delete", "do", "else", "enum", "export", "extends", "finally",
        "for", "if", "import", "in", "instanceof", "let", "new", "null", "super",
        "switch", "this", "throw", "try", "typeof", "var", "void", "while", "with",
        "yield", "arguments", "eval", "undefined", "NaN", "Infinity"].contains name then
      throw ⟨.unsupported, s, "unsupported keyword or binding"⟩
    return .ident name

private def punctuator (s : Span) (c : UInt8) (rest : List UInt8) : Except Diagnostic Kind := do
  if c == 46 && digit (rest.headD 0) then
    throw ⟨.unsupported, s, "fractional literal"⟩
  if (c == 42 || c == 43) && rest.head? == some c then
    throw ⟨.unsupported, ⟨s.start, s.stop + 1⟩, "operator outside the script grammar"⟩
  match c.toNat with
  | 33 => return .bang
  | 123 => return .lbrace
  | 125 => return .rbrace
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
    throw ⟨.unsupported, s, "token outside the script grammar"⟩

/-- ECMAScript LineSeparator and ParagraphSeparator in UTF-8. -/
def unicodeBreak : List UInt8 → Bool
  | 226 :: 128 :: c :: _ => c == 168 || c == 169
  | _ => false

-- Explicit fuel keeps validation reducible when checking a parser theorem.
private def validComment : Nat → List UInt8 → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, c :: rest =>
    if c < 128 then validComment fuel rest
    else match String.utf8DecodeChar? (c :: rest.take 3).toByteArray 0 with
      | none => false
      | some ch => validComment fuel (rest.drop (ch.utf8Size - 1))

private def comment (block : Bool) (start : Nat) :
    List UInt8 → Nat → Bool → Except Diagnostic (List UInt8 × Nat × Bool)
  | [], pos, br =>
    if block then .error ⟨.syntaxError, ⟨start, pos⟩, "unterminated block comment"⟩
    else .ok ([], pos, br)
  | c :: rest, pos, br => do
    if block && c == 42 && rest.head? == some 47 then
      return (rest.drop 1, pos + 2, br)
    let line := c == 10 || c == 13 || unicodeBreak (c :: rest)
    if line && !block then return (c :: rest, pos, br)
    comment block start rest (pos + 1) (br || line)

-- Each step consumes at least one byte. The final token locates EOF even
-- for truncated calls with trailing whitespace.
private def scan : Nat → Nat → List UInt8 → List Token → Bool → Except Diagnostic (List Token)
  | 0, pos, _, _, _ => .error ⟨.limit, ⟨pos, pos⟩, "scanner budget"⟩
  | _ + 1, pos, [], acc, br => .ok ((Token.mk .eof ⟨pos, pos⟩ br :: acc).reverse)
  | fuel + 1, pos, c :: rest, acc, br => do
    let hashbang := c == 35 && rest.head? == some 33
    if hashbang && pos != 0 then
      throw ⟨.syntaxError, ⟨pos, pos + 2⟩, "hashbang must start the script"⟩
    let block := c == 47 && rest.head? == some 42
    if hashbang || block || (c == 47 && rest.head? == some 47) then
      let (remaining, next, line) ← comment block pos (rest.drop 1) (pos + 2) br
      unless validComment (next - pos) (rest.take (next - pos - 1)) do
        throw ⟨.invalidUTF8, ⟨pos, next⟩, "invalid UTF-8 in comment"⟩
      scan fuel next remaining acc line
    else if unicodeBreak (c :: rest) then
      scan fuel (pos + 3) (rest.drop 2) acc true
    else if c == 32 || (9 ≤ c && c ≤ 13) then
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

-- Every branch either stops or recurses with at most one more token.
private theorem scan_length {fuel pos : Nat} {bs : List UInt8} {acc ts : List Token} {br : Bool}
    (h : scan fuel pos bs acc br = .ok ts) : ts.length ≤ acc.length + fuel := by
  induction fuel generalizing pos bs acc br with
  | zero => simp [scan] at h
  | succ fuel ih =>
    cases bs with
    | nil =>
      simp only [scan, Except.ok.injEq] at h
      subst ts
      simp
    | cons c rest =>
      rw [scan] at h
      simp only [bind, Except.bind, pure, Except.pure] at h
      repeat' first | contradiction | split at h
      all_goals
        have smaller := ih h
        simp only [List.length_cons] at smaller
        omega

/-- Each scanner step emits at most one token, including the final EOF. -/
theorem tokenize_length {bytes : List UInt8} {ts : List Token}
    (h : tokenize bytes = .ok ts) :
    ts.length ≤ bytes.length + 1 ∧ bytes.length ≤ maxBytes := by
  unfold tokenize at h
  split at h
  · contradiction
  · exact ⟨by simpa using scan_length h, by omega⟩

end Lemma.Script
