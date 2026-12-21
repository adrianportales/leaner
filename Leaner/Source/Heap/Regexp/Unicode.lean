import Leaner.Source.Heap.Regexp.UnicodeData

/-!
ECMA-262 §22.2.2 with the Unicode 16.0 repertoire. All lookups use
sorted immutable data and reduce in the kernel. No locale or host regexp
engine participates in parsing or evaluation.
-/
namespace Leaner.Source.Heap.Regex.Unicode

private abbrev Table := Array (Array Nat)

-- 4032 bits per block, 64 blocks per page, least significant record first.
private def read (table : Table) (bits i : Nat) : Nat :=
  let width := 4032 / bits
  let block := i / width
  let page := table[block / 64]?.getD #[]
  let n := page[block % 64]?.getD 0
  (n >>> (i % width * bits)) % (1 <<< bits)

-- Both searches exclude the pivot on every recursive call, so the
-- initial interval size always suffices even for an absent key.
private def search (table : Table) (bits : Nat) (key : Nat → Nat) (wanted : Nat) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none else
      let mid := (lo + hi) / 2
      let record := read table bits mid
      let k := key record
      if wanted < k then search table bits key wanted fuel lo mid
      else if wanted > k then search table bits key wanted fuel (mid + 1) hi
      else some record

private def inRanges (c : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if lo ≥ hi then false else
      let mid := (lo + hi) / 2
      let record := read Data.intervals 42 mid
      if c < record % 0x200000 then inRanges c fuel lo mid
      else if c > record >>> 21 then inRanges c fuel (mid + 1) hi
      else true

def contains (property c : Nat) : Bool :=
  let slice := read Data.bounds 42 property
  let lo := slice >>> 14
  let n := slice % 16384
  inRanges c n lo (lo + n)

def asciiLetter (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

def identifierStart (c : Nat) : Bool :=
  if c < 128 then c == 36 || c == 95 || asciiLetter c
  else contains Data.idStart c

def identifierPart (c : Nat) : Bool :=
  if c < 128 then identifierStart c || digit c
  else c == 0x200c || c == 0x200d || contains Data.idContinue c

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-- Property aliases are matched exactly. The first base-128 digit
distinguishes lone names from explicit gc, sc and scx values. -/
def property? (s : List Nat) : Option Nat := do
  guard (s.all (· < 128))
  let (name, tail) := s.span (· != 61)
  let (tag, value) ← match tail with
    | [] => some (1, name)
    | _ :: value =>
      if name == ascii "gc" || name == ascii "General_Category" then some (2, value)
      else if name == ascii "sc" || name == ascii "Script" then some (3, value)
      else if name == ascii "scx" || name == ascii "Script_Extensions" then some (4, value)
      else none
  -- The generator checks that no accepted name exceeds 64 characters.
  guard (value.length ≤ 64)
  let code := value.foldl (fun n c => n * 128 + c) tag
  let record ← search Data.names 224 (· >>> 10) code Data.nameCount 0 Data.nameCount
  return record % 1024

private def alternatives (full : Bool) (c : Nat) : List Nat :=
  if c < 128 then
    if !asciiLetter c then [] else
      let lower := c ||| 32
      let other := c ^^^ 32
      if full && lower == 107 then [other, 0x212a]
      else if full && lower == 115 then [other, 0x17f]
      else [other]
  else
    let key := if full then c + 0x10000 else c
    match search Data.cases 84 (· % 0x200000) key Data.caseCount 0 Data.caseCount with
    | none => []
    | some n =>
      [(n >>> 21) % 0x200000, (n >>> 42) % 0x200000, n >>> 63].filter (· != 0)

/-- The entire equivalence class, including the queried character.
Legacy mode uses single-unit uppercase with the ASCII restriction.
Both Unicode modes use simple case folding. -/
def variants (full : Bool) (c : Nat) : List Nat := c :: alternatives full c

def equal (full fold : Bool) (x y : Nat) : Bool :=
  x == y || (fold && (alternatives full x).contains y)

def stringProperty (id : Nat) : Bool := id ≥ Data.emojiBase

def lengths (id : Nat) : List Nat :=
  if stringProperty id then Data.stringLengths[id - Data.emojiBase]?.getD [] else [1]

/-- Non-singleton emoji sequences use an exact base-2²¹ key. The low six
bits of a record describe the six disjoint source properties of strings.
RGI_Emoji is their union. -/
def sequence (id : Nat) (fold : Bool) (s : List Nat) : Bool := Id.run do
  if !stringProperty id || s.length > 10 then return false
  let code := s.foldl (fun n c =>
    let cp := if fold then (variants true c).foldl Nat.min c else c
    (n <<< 21) + cp) 1
  let some record := search Data.sequences 224 (· >>> 6) code Data.sequenceCount 0
      Data.sequenceCount | return false
  let index := id - Data.emojiBase
  return index == 6 || (index < 6 && record.testBit index)

theorem equal_refl (full fold : Bool) (c : Nat) : equal full fold c c = true := by
  simp [equal]

example : equal true true 0x212a 75 = true := by decide +kernel
example : equal false true 0x212a 75 = false := by decide +kernel
example : identifierStart 0x10400 = true := by decide +kernel
example : identifierPart 0xd800 = false := by decide +kernel
example : ((property? (ascii "Script=Greek")).any (fun p => contains p 0x3c2)) =
    true := by decide +kernel
example : ((property? (ascii "RGI_Emoji")).any (fun p =>
    sequence p false [0x1f469, 0x200d, 0x1f4bb])) = true := by decide +kernel

end Leaner.Source.Heap.Regex.Unicode
