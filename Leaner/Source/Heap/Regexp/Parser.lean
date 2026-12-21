import Leaner.Source.Heap.Regexp.Model

/-!
Pattern grammar from ECMA-262 2025 §22.2.1 and Annex B.1.2. A first pass
counts groups for decimal and named escape disambiguation. The parser
then consumes source characters, explicitly stacking pending groups.
Every scanning loop is bounded by the initial length plus one. Each
transition consumes at least one character, including each descent into
a nested class. These bounds impose no separate pattern size limit.
-/
namespace Leaner.Source.Heap.Regex

private abbrev Chars := List Nat

private structure Mode where
  flags : Flags
  total : Nat
  named : Bool
  budget : Nat

-- Only v mode nests character classes. Parentheses inside a class and
-- escaped parentheses cannot contribute to the number of captures.
private def countGroups (nested : Bool) : Chars → Nat → Nat → Bool → Nat × Bool
  | [], _, count, named => (count, named)
  | 92 :: _ :: rest, depth, count, named => countGroups nested rest depth count named
  | 91 :: rest, depth, count, named =>
    countGroups nested rest (if nested then depth + 1 else 1) count named
  | 93 :: rest, depth, count, named => countGroups nested rest (depth - 1) count named
  | 40 :: rest, 0, count, named =>
    match rest with
    | 63 :: 60 :: 61 :: _ | 63 :: 60 :: 33 :: _ => countGroups nested rest 0 count named
    | 63 :: 60 :: _ => countGroups nested rest 0 (count + 1) true
    | 63 :: _ => countGroups nested rest 0 count named
    | _ => countGroups nested rest 0 (count + 1) named
  | _ :: rest, depth, count, named => countGroups nested rest depth count named

private def decimal (xs : Chars) : Nat × Chars :=
  let (digits, tail) := xs.span Unicode.digit
  (digits.foldl (fun n c => n * 10 + (c - 48)) 0, tail)

private def hex (c : Nat) : Nat :=
  if Unicode.digit c then c - 48
  else if 65 ≤ c && c ≤ 70 then c - 55
  else if 97 ≤ c && c ≤ 102 then c - 87
  else 16

private def fixedHex : Nat → Chars → Nat → Option (Nat × Chars)
  | 0, xs, n => some (n, xs)
  | _ + 1, [], _ => none
  | k + 1, c :: rest, n =>
    if hex c < 16 then fixedHex k rest (16 * n + hex c) else none

private def pair (a b : Nat) : Bool :=
  0xd800 ≤ a && a ≤ 0xdbff && 0xdc00 ≤ b && b ≤ 0xdfff

private def point (a b : Nat) : Nat :=
  0x10000 + (a - 0xd800) * 1024 + (b - 0xdc00)

-- Only two consecutive fixed-width Unicode escapes can combine across
-- an escape boundary. Braced and raw surrogate characters stay separate.
private def unicodeEscape (full : Bool) (xs : Chars) : Option (Nat × Chars) := do
  if full then
    if let 123 :: tail := xs then
      let (digits, 125 :: rest) := tail.span (fun c => hex c < 16) | none
      guard (!digits.isEmpty)
      let n := digits.foldl (fun n c => min 0x110000 (n * 16 + hex c)) 0
      guard (n < 0x110000)
      return (n, rest)
  let (a, tail) ← fixedHex 4 xs 0
  if full then
    if let 92 :: 117 :: rest := tail then
      if let some (b, last) := fixedHex 4 rest 0 then
        if pair a b then return (point a b, last)
  return (a, tail)

private def encodePoint (c : Nat) : Units :=
  if c < 65536 then [c.toUInt16] else
    [(0xd800 + (c - 65536) / 1024).toUInt16, (0xdc00 + (c - 65536) % 1024).toUInt16]

-- Identifier escapes use Unicode syntax even in a legacy pattern.
private def identifierPoint : Chars → Option (Nat × Chars)
  | [] => none
  | 92 :: 117 :: tail => unicodeEscape true tail
  | a :: b :: rest =>
    if pair a b then some (point a b, rest) else some (a, b :: rest)
  | [a] => some (a, [])

private def nameLoop : Nat → Chars → Chars → Except ParseError (Units × Chars)
  | 0, _, _ => .error (.unsupported "identifier scan bound")
  | _ + 1, 62 :: tail, rev =>
    if rev.isEmpty then .error .syntax else .ok (rev.reverse.flatMap encodePoint, tail)
  | n + 1, xs, rev => do
    let some (c, tail) := identifierPoint xs | throw .syntax
    let valid := if rev.isEmpty then Unicode.identifierStart c else Unicode.identifierPart c
    if !valid then throw .syntax
    nameLoop n tail (c :: rev)

private def octal : Nat → Chars → Nat → Nat × Chars
  | 0, xs, n => (n, xs)
  | _ + 1, [], n => (n, [])
  | k + 1, c :: xs, n =>
    if 48 ≤ c && c ≤ 55 then octal k xs (8 * n + (c - 48)) else (n, c :: xs)

private def reserved (c : Nat) : Bool :=
  [38, 45, 33, 35, 37, 44, 58, 59, 60, 61, 62, 64, 96, 126].contains c

private def syntaxChar (c : Nat) : Bool :=
  [94, 36, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124, 47].contains c

private def characterEscape (m : Mode) (inside : Bool) (xs : Chars) : Except ParseError (Nat × Chars) := do
  let c :: tail := xs | throw .syntax
  let full := m.flags.fullUnicode
  match c with
  | 102 => return (12, tail)
  | 110 => return (10, tail)
  | 114 => return (13, tail)
  | 116 => return (9, tail)
  | 118 => return (11, tail)
  | 99 =>
    if let d :: rest := tail then
      if Unicode.asciiLetter d || (inside && !full && (Unicode.digit d || d == 95)) then
        return (d % 32, rest)
    if full then throw .syntax
    -- An invalid legacy control escape consumes the backslash only.
    return (92, xs)
  | _ => pure ()
  if inside && c == 98 then return (8, tail)
  if c == 48 && !tail.head?.any Unicode.digit then return (0, tail)
  if !full && 48 ≤ c && c ≤ 55 then
    return octal (if c ≤ 51 then 2 else 1) tail (c - 48)
  if c == 120 then
    if let some result := fixedHex 2 tail 0 then return result
  if c == 117 then
    if let some result := unicodeEscape full tail then return result
  if full then
    if syntaxChar c || (inside && (c == 45 || (m.flags.unicodeSets && reserved c))) then
      return (c, tail)
    throw .syntax
  if m.named && c == 107 then throw .syntax
  return (c, tail)

private def propertyEscape (sets negative : Bool) (xs : Chars) : Except ParseError (ClassSet × Chars) := do
  let 123 :: body := xs | throw .syntax
  let (name, 125 :: tail) := body.span (· != 125) | throw .syntax
  let some id := Unicode.property? name | throw .syntax
  if Unicode.stringProperty id && (!sets || negative) then throw .syntax
  -- With i, u complements a property before closing under folding,
  -- whereas v complements the folded set.
  let set := if sets && negative then .complement (.property id false)
    else ClassSet.property id negative
  return (set, tail)

private def classEscape (m : Mode) (inside : Bool) (xs : Chars) : Except ParseError (ClassSet × Chars) := do
  let c :: tail := xs | throw .syntax
  match c with
  | 100 => return (.digits, tail)
  | 68 => return (.complement .digits, tail)
  | 115 => return (.spaces, tail)
  | 83 => return (.complement .spaces, tail)
  | 119 => return (.words, tail)
  | 87 => return (.complement .words, tail)
  | _ => pure ()
  if m.flags.fullUnicode && (c == 112 || c == 80) then
    propertyEscape m.flags.unicodeSets (c == 80) tail
  else
    let (c, rest) ← characterEscape m inside xs
    return (.char c, rest)

private def classAtom (m : Mode) : Chars → Except ParseError (ClassSet × Chars)
  | [] | 93 :: _ => .error .syntax
  | 92 :: xs => classEscape m true xs
  | c :: xs => .ok (.char c, xs)

private def addItem (acc item : ClassSet) : ClassSet :=
  match acc with
  | .empty => item
  | _ => .union acc item

private def rangeSet (full : Bool) (a b : ClassSet) : Except ParseError ClassSet :=
  match a, b with
  | .char x, .char y => if x ≤ y then .ok (.range x y) else .error .syntax
  | _, _ =>
    if full then .error .syntax else .ok (.union (.union a (.char 45)) b)

private def closeClass (negative : Bool) (set : ClassSet) (tail : Chars) : Except ParseError (ClassSet × Chars) :=
  if !negative then .ok (set, tail)
  else if set.mayContainStrings then .error .syntax
  else .ok (.complement set, tail)

private def classLoop (m : Mode) (negative : Bool) : Nat → Chars → ClassSet → Except ParseError (ClassSet × Chars)
  | 0, _, _ => .error (.unsupported "character class scan bound")
  | _ + 1, 93 :: tail, acc => closeClass negative acc tail
  | n + 1, xs, acc => do
    let (a, tail) ← classAtom m xs
    if let 45 :: c :: rest := tail then
      if c != 93 then
        let (b, last) ← classAtom m (c :: rest)
        let set ← rangeSet m.flags.fullUnicode a b
        return ← classLoop m negative n last (addItem acc set)
    classLoop m negative n tail (addItem acc a)

private def setCharacter (m : Mode) : Chars → Except ParseError (Nat × Chars)
  | [] => .error .syntax
  | 92 :: xs => characterEscape m true xs
  | c :: xs =>
    let syntaxPunct := [40, 41, 91, 93, 123, 125, 47, 45, 124].contains c
    let double := [38, 33, 35, 36, 37, 42, 43, 44, 46, 58, 59, 60, 61, 62, 63,
                   64, 94, 96, 126].contains c
    if syntaxPunct || (double && xs.head? == some c) then .error .syntax else .ok (c, xs)

private def stringLoop (m : Mode) : Nat → Chars → Chars → List Chars → Except ParseError (ClassSet × Chars)
  | 0, _, _, _ => .error (.unsupported "class string scan bound")
  | _ + 1, 125 :: tail, rev, strings => .ok (.strings (rev.reverse :: strings), tail)
  | n + 1, 124 :: tail, rev, strings => stringLoop m n tail [] (rev.reverse :: strings)
  | n + 1, xs, rev, strings => do
    let (c, tail) ← setCharacter m xs
    stringLoop m n tail (c :: rev) strings

private def setAtom (m : Mode) : Chars → Except ParseError (ClassSet × Chars)
  | 92 :: 113 :: 123 :: rest => stringLoop m m.budget rest [] []
  | 92 :: xs => classEscape m true xs
  | xs => do
    let (c, tail) ← setCharacter m xs
    return (.char c, tail)

private def setItem (m : Mode) (xs : Chars) : Except ParseError (ClassSet × Chars) := do
  let (a, tail) ← setAtom m xs
  match a, tail with
  | .char _, 45 :: 45 :: _ => return (a, tail)
  | .char _, 45 :: rest =>
    let (b, last) ← setCharacter m rest
    return (← rangeSet true a (.char b), last)
  | _, _ => return (a, tail)

private inductive Join where
  | start | single | union | inter | minus
  deriving DecidableEq

-- Intersections and subtractions have only operands, never a bare
-- range or concatenated union. Mixing operators requires nesting.
private def joinKind (kind : Join) (xs : Chars) : Except ParseError (Join × Chars) := do
  if kind = .start then return (.single, xs)
  match xs with
  | 38 :: 38 :: tail =>
    if (kind != .single && kind != .inter) || tail.head? == some 38 then throw .syntax
    return (.inter, tail)
  | 45 :: 45 :: tail =>
    if kind != .single && kind != .minus then throw .syntax
    return (.minus, tail)
  | _ =>
    if kind == .minus || kind == .inter then throw .syntax
    return (.union, xs)

private def classStart : Chars → Bool × Chars
  | 94 :: xs => (true, xs)
  | xs => (false, xs)

private def setsLoop (m : Mode) : Nat → Chars → Bool → Join → ClassSet → Except ParseError (ClassSet × Chars)
  | 0, _, _, _, _ => .error (.unsupported "Unicode sets scan bound")
  | _ + 1, 93 :: tail, neg, _, acc => closeClass neg acc tail
  | n + 1, xs, neg, kind, acc => do
    let (action, rest) ← joinKind kind xs
    let (item, tail) ← match rest with
      | 91 :: body =>
        let (invert, inner) := classStart body
        setsLoop m n inner invert .start .empty
      | _ => setItem m rest
    let range := match rest, item with
      | 91 :: _, _ => false
      | _, .range .. => true
      | _, _ => false
    if range && (action == .inter || action == .minus) then throw .syntax
    let combined := match action with
      | .inter => .inter acc item
      | .minus => .minus acc item
      | _ => addItem acc item
    setsLoop m n tail neg (if range then .union else action) combined

private def characterClass (m : Mode) (input : Chars) : Except ParseError (ClassSet × Chars) :=
  let (neg, xs) := classStart input
  if m.flags.unicodeSets then setsLoop m m.budget xs neg .start .empty
  else classLoop m neg m.budget xs .empty

private def quantifier : Chars → Option (Nat × Option Nat × Chars)
  | 42 :: xs => some (0, none, xs)
  | 43 :: xs => some (1, none, xs)
  | 63 :: xs => some (0, some 1, xs)
  | 123 :: xs => do
    guard (xs.head?.any Unicode.digit)
    let (lo, rest) := decimal xs
    match rest with
    | 125 :: tail => return (lo, some lo, tail)
    | 44 :: 125 :: tail => return (lo, none, tail)
    | 44 :: body =>
      guard (body.head?.any Unicode.digit)
      let (hi, 125 :: tail) := decimal body | none
      return (lo, some hi, tail)
    | _ => none
  | _ => none

private def quantify (body : Expr) (canRepeat : Bool) (before count : Nat) (xs : Chars) :
    Except ParseError (Expr × Chars) := do
  let some (lo, hi, rest) := quantifier xs | return (body, xs)
  if !canRepeat || hi.any (· < lo) then throw .syntax
  let (greedy, tail) := match rest with
    | 63 :: tail => (false, tail)
    | _ => (true, rest)
  return (.repeat ⟨lo, hi, greedy, before, count⟩ body, tail)

private def escapeAtom (m : Mode) (xs : Chars) : Except ParseError (Expr × Chars) := do
  let c :: tail := xs | throw .syntax
  let fold := m.flags.ignoreCase
  if c == 98 || c == 66 then
    return (.assertion (.boundary (m.flags.fullUnicode && fold) (c == 66)), tail)
  if c == 107 && m.named then
    let 60 :: body := tail | throw .syntax
    let (name, rest) ← nameLoop m.budget body []
    return (.reference fold (.name name), rest)
  if 49 ≤ c && c ≤ 57 then
    -- A forward reference is allowed. An oversized decimal escape
    -- falls back to Annex B octal or identity syntax only in legacy mode.
    let (n, rest) := decimal xs
    if n ≤ m.total then return (.reference fold (.number n), rest)
    if m.flags.fullUnicode then throw .syntax
  let (set, rest) ← classEscape m false xs
  return (.atom fold set, rest)

private def atom (m : Mode) (c : Nat) (xs : Chars) : Except ParseError (Expr × Chars) := do
  let f := m.flags
  match c with
  | 94 => return (.assertion (.start f.multiline), xs)
  | 36 => return (.assertion (.finish f.multiline), xs)
  | 46 => return (.atom f.ignoreCase (.dot f.dotAll), xs)
  | 92 => return ← escapeAtom m xs
  | 91 =>
    let (set, tail) ← characterClass m xs
    return (.atom f.ignoreCase set, tail)
  | 42 | 43 | 63 => throw .syntax
  | 123 | 125 | 93 =>
    if f.fullUnicode || (quantifier (c :: xs)).isSome then throw .syntax
  | _ => pure ()
  return (.atom f.ignoreCase (.char c), xs)

private def modifier (c : Nat) : Bool := c == 105 || c == 109 || c == 115

private def modifiers (flags : Flags) (xs : Chars) : Except ParseError (Flags × Chars) := do
  let (on, rest) := xs.span modifier
  let (off, tail) ← match rest with
    | 45 :: body => do
      let (off, tail) := body.span modifier
      if on.isEmpty && off.isEmpty then throw .syntax
      pure (off, tail)
    | _ => pure ([], rest)
  let 58 :: last := tail | throw .syntax
  let both := on ++ off
  if both.length > 3 || both.eraseDups.length != both.length then throw .syntax
  let change := fun c old => on.contains c || (old && !off.contains c)
  return ({ flags with ignoreCase := change 105 flags.ignoreCase,
                       multiline := change 109 flags.multiline,
                       dotAll := change 115 flags.dotAll }, last)

private inductive Group where
  | capture (name : Option Units)
  | plain (flags : Flags)
  | look (behind negative : Bool)

private def groupHeader (m : Mode) : Chars → Except ParseError (Group × Chars)
  | 63 :: 61 :: xs => .ok (.look false false, xs)
  | 63 :: 33 :: xs => .ok (.look false true, xs)
  | 63 :: 60 :: 61 :: xs => .ok (.look true false, xs)
  | 63 :: 60 :: 33 :: xs => .ok (.look true true, xs)
  | 63 :: 60 :: xs => do
    let (name, rest) ← nameLoop m.budget xs []
    return (.capture (some name), rest)
  | 63 :: xs => do
    let (flags, rest) ← modifiers m.flags xs
    return (.plain flags, rest)
  | xs => .ok (.capture none, xs)

-- A name can be declared again only across disjoint alternatives of
-- a common enclosing disjunction. Keep the inherited and current names
-- separate from names in completed alternatives until the group closes.
private structure Branch where
  flags : Flags
  current : Option Expr := none
  alternatives : Option Expr := none
  inherited : List Units := []
  active : List Units := []
  completed : List Units := []

private def Branch.append (b : Branch) (item : Expr) : Branch :=
  let next := match b.current with
    | none => item
    | some prior => Expr.seq prior item
  { b with current := some next }

private def Branch.finish (b : Branch) : Expr :=
  let body := b.current.getD .empty
  match b.alternatives with
  | none => body
  | some prior => .choice prior body

private def Branch.next (b : Branch) : Branch :=
  { b with current := none, alternatives := some b.finish, active := [],
           completed := b.active ++ b.completed }

private structure Enclosing where
  outer : Branch
  group : Group
  before : Nat

private structure Build where
  branch : Branch
  enclosing : List Enclosing := []
  count : Nat := 0
  names : List (Units × Nat) := []
  references : List Units := []

private def beginGroup (s : Build) (group : Group) : Except ParseError Build := do
  let mut outer := s.branch
  let mut flags := outer.flags
  let mut names := s.names
  let mut count := s.count
  match group with
  | .capture name =>
    count := count + 1
    if let some key := name then
      if outer.inherited.contains key || outer.active.contains key then throw .syntax
      names := (key, count) :: names
      outer := { outer with active := key :: outer.active }
  | .plain inner => flags := inner
  | .look .. => pure ()
  let branch : Branch := { flags, inherited := outer.active ++ outer.inherited }
  return { s with count, names, branch, enclosing := ⟨outer, group, s.count⟩ :: s.enclosing }

private def endGroup (s : Build) (xs : Chars) : Except ParseError (Build × Chars) := do
  let frame :: enclosing := s.enclosing | throw .syntax
  let inner := s.branch.finish
  let (item, canRepeat) := match frame.group with
    | .capture _ => (Expr.capture (frame.before + 1) inner, true)
    | .plain _ => (inner, true)
    | .look back neg => (Expr.look back neg inner, !back && !s.branch.flags.fullUnicode)
  let (body, tail) ← quantify item canRepeat frame.before (s.count - frame.before) xs
  let names := s.branch.active ++ s.branch.completed ++ frame.outer.active
  let branch := { (frame.outer.append body) with active := names }
  return ({ s with branch, enclosing }, tail)

private def pushAtom (m : Mode) (s : Build) (c : Nat) (xs : Chars) :
    Except ParseError (Build × Chars) := do
  let (item, rest) ← atom m c xs
  let canRepeat := match item with | .assertion _ => false | _ => true
  let references := match item with
    | .reference _ (.name key) => key :: s.references
    | _ => s.references
  let (body, tail) ← quantify item canRepeat s.count 0 rest
  return ({ s with branch := s.branch.append body, references }, tail)

private def build (m : Mode) : Nat → Chars → Build → Except ParseError Build
  | _, [], s => .ok s
  | 0, _, _ => .error (.unsupported "pattern scan bound")
  | n + 1, c :: xs, s => do
    let mode := { m with flags := s.branch.flags }
    let (next, tail) ← match c with
      | 40 => do
        let (header, rest) ← groupHeader mode xs
        pure (← beginGroup s header, rest)
      | 41 => endGroup s xs
      | 124 => pure ({ s with branch := s.branch.next }, xs)
      | _ => pushAtom mode s c xs
    build m n tail next

/-- Parse the source as passed to the RegExp constructor, without literal
delimiters. Names are stored in declaration order and resolved only after
the full pattern is available, allowing forward and disjoint references. -/
def parse (source flags : Units) : Except ParseError Pattern := do
  let f ← parseFlags flags
  let chars := if f.fullUnicode then Regexp.decode source [] else source.map UInt16.toNat
  let (count, named) := countGroups f.unicodeSets chars 0 0 false
  if count ≥ 4294967295 then throw .syntax
  let mode : Mode := ⟨f, count, named || f.fullUnicode, chars.length + 1⟩
  let s ← build mode mode.budget chars { branch := { flags := f } }
  if !s.enclosing.isEmpty then throw .syntax
  if s.count ≠ count then throw (.unsupported "capture inventory mismatch")
  if s.references.any (fun key => !(s.names.any (fun p => p.1 == key))) then throw .syntax
  return ⟨source, f, s.count, s.names.reverse, s.branch.finish⟩

theorem parse_info {source flags : Units} {p : Pattern} (h : parse source flags = .ok p) :
    p.source = source ∧ parseFlags flags = .ok p.flags := by
  unfold parse at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | contradiction | cases h; exact ⟨rfl, by assumption⟩

end Leaner.Source.Heap.Regex
