import Lemma.Script.Strings
import Lemma.Source.Operators

namespace Lemma.Script

inductive AssignOp where
  | set | binary (op : Source.BinOp) | logicalAnd | logicalOr | nullish
  deriving Repr, DecidableEq

inductive Kind where
  | lbrace | rbrace | console | log | dot | lparen | rparen | plus | star | semi | eof
  | number (n : Nat)
  | functionKw | returnKw | ifKw | elseKw | bang | arrow | withKw | throwKw | newKw
  | classKw | extendsKw | superKw | tryKw | catchKw | finallyKw | thisKw | instanceOfKw
  | lexical (writable : Bool)
  | assign | comma | nullLit
  | lbracket | rbracket | colon | spread
  | compound (op : AssignOp)
  | boolean (b : Bool)
  | stringLiteral (units : List UInt16) (escaped : Bool)
  | ident (name : String)
  | deleteKw
  | privateName (name : String)
  | inKw
  -- The parser replaces a complete, validated class with its template index.
  | classBody (index : Nat) (name : Option String)
  | functionBody (index : Nat) (strict : Bool)
  | accessorBody (index : Nat) (key : String) (setter strict : Bool)
  -- Only an embedding can reserve a name as a statement-level host call.
  | hostFn (name : String)
  deriving Repr, DecidableEq

structure Token where
  kind : Kind
  span : Span
  lineBreakBefore : Bool
  deriving Repr, DecidableEq

private def digit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
private def word (c : UInt8) : Bool :=
  digit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95 || c == 36

private def identifierKind (s : Span) (name : String) (escaped property : Bool) :
    Except Diagnostic Kind := do
  if escaped && !property && ["function", "return", "if", "else", "const", "null", "true", "false",
      "class", "extends", "delete", "super", "in", "try", "catch", "finally", "this", "throw", "new", "instanceof"].contains name then
    throw ⟨.syntaxError, s, "reserved word cannot contain escapes"⟩
  if property && name != "log" then return .ident name
  match name with
  | "console" => return .console
  | "log" => return .log
  | "function" => return .functionKw
  | "return" => return .returnKw
  | "if" => return .ifKw
  | "else" => return .elseKw
  | "with" => return .withKw
  | "delete" => return .deleteKw
  | "super" => return .superKw
  | "in" => return .inKw
  | "class" => return .classKw
  | "extends" => return .extendsKw
  | "try" => return .tryKw
  | "catch" => return .catchKw
  | "finally" => return .finallyKw
  | "this" => return .thisKw
  | "instanceof" => return .instanceOfKw
  | "throw" => return .throwKw
  | "new" => return .newKw
  | "let" =>
    if escaped then throw ⟨.unsupported, s, "escaped contextual keyword"⟩
    return .lexical true
  | "const" => return .lexical false
  | "null" => return .nullLit
  | "true" => return .boolean true
  | "false" => return .boolean false
  | _ =>
    if ["await", "break", "case", "continue", "debugger",
        "default", "do", "enum", "export",
        "for", "import",
        "switch", "typeof", "var", "void", "while",
        "NaN", "Infinity"].contains name then
      throw ⟨.unsupported, s, "unsupported keyword or binding"⟩
    return .ident name

def Kind.assignment? : Kind → Option AssignOp
  | .assign => some .set
  | .compound op => some op
  | _ => none

-- Match the longest assignment first, leaving ** and ++ outside the grammar.
private def compound : List UInt8 → Option (AssignOp × Nat)
  | 62 :: 62 :: 62 :: 61 :: _ => some (.binary .ushr, 4)
  | 62 :: 62 :: 61 :: _ => some (.binary .shr, 3)
  | 60 :: 60 :: 61 :: _ => some (.binary .shl, 3)
  | 42 :: 42 :: 61 :: _ => some (.binary .power, 3)
  | 38 :: 38 :: 61 :: _ => some (.logicalAnd, 3)
  | 124 :: 124 :: 61 :: _ => some (.logicalOr, 3)
  | 63 :: 63 :: 61 :: _ => some (.nullish, 3)
  | 43 :: 61 :: _ => some (.binary .add, 2)
  | 45 :: 61 :: _ => some (.binary .sub, 2)
  | 42 :: 61 :: _ => some (.binary .mul, 2)
  | 47 :: 61 :: _ => some (.binary .div, 2)
  | 37 :: 61 :: _ => some (.binary .rem, 2)
  | 38 :: 61 :: _ => some (.binary .bitAnd, 2)
  | 124 :: 61 :: _ => some (.binary .bitOr, 2)
  | 94 :: 61 :: _ => some (.binary .bitXor, 2)
  | _ => none

private def punctuator (s : Span) (c : UInt8) (rest : List UInt8) : Except Diagnostic Kind := do
  if c == 46 && digit (rest.headD 0) then
    throw ⟨.unsupported, s, "fractional literal"⟩
  if (c == 42 || c == 43) && rest.head? == some c then
    throw ⟨.unsupported, ⟨s.start, s.stop + 1⟩, "operator outside the script grammar"⟩
  if rest.head? == some 61 && [33, 61].contains c then
    throw ⟨.unsupported, ⟨s.start, s.stop + 1⟩, "operator outside the script grammar"⟩
  match c.toNat with
  | 33 => return .bang
  | 91 => return .lbracket
  | 93 => return .rbracket
  | 58 => return .colon
  | 123 => return .lbrace
  | 125 => return .rbrace
  | 40 => return .lparen
  | 41 => return .rparen
  | 42 => return .star
  | 43 => return .plus
  | 44 => return .comma
  | 61 => return .assign
  | 46 => return .dot
  | 59 => return .semi
  | _ =>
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

-- Each token has an exclusive byte end and a suffix to scan next.
private def nextToken (fuel pos : Nat) (c : UInt8) (rest : List UInt8) (ch : Char)
    (property : Bool) : Except Diagnostic (Kind × Nat × List UInt8) := do
  if c == 34 || c == 39 then
    let str ← Strings.literal c pos fuel (pos + 1) rest [] false
    return (.stringLiteral str.units str.escaped, str.stop, str.rest)
  if digit c then
    let (tail, remaining) := rest.span word
    let span := Span.mk pos (pos + 1 + tail.length)
    if remaining.head? == some 46 then
      throw ⟨.unsupported, span, "fractional literal"⟩
    unless tail.all digit && tail.length < 9 && (c != 48 || tail.isEmpty) do
      throw ⟨.unsupported, span, "expected a decimal integer of one to nine digits without leading zeros"⟩
    let n := tail.foldl (fun n d => 10 * n + (d.toNat - 48)) (c.toNat - 48)
    return (.number n, span.stop, remaining)
  if c == 35 then
    let id ← Characters.identifier fuel (pos + 1) rest [] false
    if id.name.isEmpty then
      throw ⟨.syntaxError, ⟨pos, pos + 1⟩, "expected a private identifier after '#'"⟩
    return (.privateName id.name, id.stop, id.rest)
  if c == 92 || Lemma.Source.Heap.Regex.Unicode.identifierStart ch.toNat then
    let id ← Characters.identifier (fuel + 1) pos (c :: rest) [] false
    let kind ← identifierKind ⟨pos, id.stop⟩ id.name id.escaped property
    return (kind, id.stop, id.rest)
  if c == 61 && rest.head? == some 62 then
    return (.arrow, pos + 2, rest.drop 1)
  if c == 46 && rest.take 2 == [46, 46] then
    return (.spread, pos + 3, rest.drop 2)
  if let some (op, size) := compound (c :: rest) then
    return (.compound op, pos + size, rest.drop (size - 1))
  let kind ← punctuator ⟨pos, pos + 1⟩ c rest
  return (kind, pos + 1, rest)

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
    else
      let ch ← Characters.decode pos c rest
      if c == 10 || c == 13 || Characters.whiteSpace ch.toNat then
        scan fuel (pos + ch.utf8Size) (rest.drop (ch.utf8Size - 1)) acc (br || c == 10 || c == 13)
      else
        let (kind, stop, tail) ← nextToken fuel pos c rest ch (acc.head?.any (·.kind == .dot))
        scan fuel stop tail (⟨kind, ⟨pos, stop⟩, br⟩ :: acc) false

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
