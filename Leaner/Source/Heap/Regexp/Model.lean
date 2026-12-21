import Leaner.Source.Heap.Base
import Leaner.Source.Regexp
import Leaner.Source.Heap.Regexp.Unicode

/-!
ECMA-262 2025 §22.2. Public results and the syntax tree consumed by the
bounded interpreter. Flag modifiers on subexpressions are compiled into
the affected atoms. A group number is always one-based.
-/
namespace Leaner.Source.Heap.Regex

inductive ParseError where
  | syntax
  | unsupported (feature : String)
  deriving DecidableEq, Repr

structure Flags where
  hasIndices : Bool := false
  global : Bool := false
  ignoreCase : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  unicode : Bool := false
  unicodeSets : Bool := false
  sticky : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Flags.fullUnicode (f : Flags) : Bool := f.unicode || f.unicodeSets

def Flags.stateful (f : Flags) : Bool := f.global || f.sticky

def Flags.text (f : Flags) : Units :=
  let pairs : List (Bool × UInt16) := [(f.hasIndices, 100), (f.global, 103),
    (f.ignoreCase, 105), (f.multiline, 109), (f.dotAll, 115), (f.unicode, 117),
    (f.unicodeSets, 118), (f.sticky, 121)]
  pairs.filterMap (fun p => if p.1 then some p.2 else none)

private def addFlag (f : Flags) (c : UInt16) : Except ParseError Flags :=
  match c with
  | 100 => if f.hasIndices then .error .syntax else .ok { f with hasIndices := true }
  | 103 => if f.global then .error .syntax else .ok { f with global := true }
  | 105 => if f.ignoreCase then .error .syntax else .ok { f with ignoreCase := true }
  | 109 => if f.multiline then .error .syntax else .ok { f with multiline := true }
  | 115 => if f.dotAll then .error .syntax else .ok { f with dotAll := true }
  | 117 => if f.fullUnicode then .error .syntax else .ok { f with unicode := true }
  | 118 => if f.fullUnicode then .error .syntax else .ok { f with unicodeSets := true }
  | 121 => if f.sticky then .error .syntax else .ok { f with sticky := true }
  | _ => .error .syntax

def parseFlags (flags : Units) : Except ParseError Flags := flags.foldlM addFlag {}

/-- All externally visible boundaries are UTF-16 code-unit indices. -/
structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited

def Span.slice (span : Span) (input : Units) : Units :=
  (input.drop span.start).take (span.stop - span.start)

structure Match where
  whole : Span
  captures : List (Option Span)
  named : List (Units × Option Span)
  deriving DecidableEq, Repr

inductive Result where
  | miss (lastIndex : Nat)
  | hit (result : Match) (lastIndex : Nat)
  | limit
  deriving DecidableEq, Repr

def line (c : Nat) : Bool := c == 10 || c == 13 || c == 0x2028 || c == 0x2029

def word (fullFold : Bool) (c : Nat) : Bool :=
  Unicode.asciiLetter c || Unicode.digit c || c == 95 ||
    (fullFold && (c == 0x17f || c == 0x212a))

inductive Assertion where
  | start (multiline : Bool)
  | finish (multiline : Bool)
  | boundary (fullFold negative : Bool)
  deriving DecidableEq, Repr

def Assertion.holds (prev curr : Option Nat) : Assertion → Bool
  | .start m => prev.isNone || (m && prev.any line)
  | .finish m => curr.isNone || (m && curr.any line)
  | .boundary fullFold neg => (prev.any (word fullFold) != curr.any (word fullFold)) != neg

/-- A predicate over finite strings represents a class set. Every leaf
has a finite set of possible lengths, including zero for an empty string
inside a class string disjunction. -/
inductive ClassSet where
  | empty
  | char (c : Nat)
  | range (lo hi : Nat)
  | dot (all : Bool)
  | digits | spaces | words
  | property (id : Nat) (negatedBeforeFold : Bool)
  | strings (items : List (List Nat))
  | union (a b : ClassSet)
  | inter (a b : ClassSet)
  | minus (a b : ClassSet)
  | complement (a : ClassSet)
  deriving DecidableEq, Repr

def ClassSet.mayContainStrings : ClassSet → Bool
  | .property id _ => Unicode.stringProperty id
  | .strings ss => ss.any (fun s => s.length != 1)
  | .union a b => a.mayContainStrings || b.mayContainStrings
  | .inter a b => a.mayContainStrings && b.mayContainStrings
  | .minus a _ => a.mayContainStrings
  | _ => false

private def insertLength (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if x = n then x :: xs else if x < n then n :: x :: xs else x :: insertLength n xs

/-- Candidates are longest first. Equal-length strings that both match
the same input have identical effects, so one candidate per length suffices. -/
def ClassSet.lengths : ClassSet → List Nat
  | .empty => []
  | .property id _ => Unicode.lengths id
  | .strings ss => ss.foldl (fun acc s => insertLength s.length acc) []
  | .union a b => a.lengths.foldl (fun acc n => insertLength n acc) b.lengths
  | .inter a b =>
    let right := b.lengths
    a.lengths.filter right.contains
  | .minus a _ => a.lengths
  | _ => [1]

def sameChars (full fold : Bool) : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Unicode.equal full fold x y && sameChars full fold xs ys
  | _, _ => false

private def single (s : List Nat) (p : Nat → Bool) : Bool :=
  match s with
  | [x] => p x
  | _ => false

private def folded (full fold : Bool) (x : Nat) (p : Nat → Bool) : Bool :=
  if fold then (Unicode.variants full x).any p else p x

def ClassSet.accepts (full fold : Bool) (s : List Nat) : ClassSet → Bool
  | .empty => false
  | .char c => single s (Unicode.equal full fold c)
  | .range a b => single s (fun x => folded full fold x (fun y => a ≤ y && y ≤ b))
  | .dot all => single s (fun x => all || !line x)
  | .digits => single s Unicode.digit
  | .spaces => single s (fun c => c < 65536 && StringNumeric.isSpace c.toUInt16)
  | .words => single s (word (full && fold))
  | .property id neg =>
    match s with
    | [x] => folded full fold x (fun c => Unicode.contains id c != neg)
    | _ => Unicode.sequence id fold s
  | .strings ss => ss.any (sameChars full fold s)
  | .union a b => a.accepts full fold s || b.accepts full fold s
  | .inter a b => a.accepts full fold s && b.accepts full fold s
  | .minus a b => a.accepts full fold s && !b.accepts full fold s
  | .complement a => s.length == 1 && !a.accepts full fold s

inductive Reference where
  | number (idx : Nat)
  | name (key : Units)
  deriving DecidableEq, Repr

structure Quantifier where
  least : Nat
  most : Option Nat
  greedy : Bool
  /-- Clear groups before+1 through before+count at each iteration. -/
  before : Nat
  count : Nat
  deriving DecidableEq, Repr

inductive Expr where
  | empty
  | seq (a b : Expr)
  | choice (a b : Expr)
  | assertion (test : Assertion)
  | consume (fold : Bool) (set : ClassSet) (lengths : List Nat)
  | reference (fold : Bool) (target : Reference)
  | capture (idx : Nat) (body : Expr)
  | look (behind negative : Bool) (body : Expr)
  | repeat (q : Quantifier) (body : Expr)
  deriving DecidableEq, Repr

def Expr.atom (fold : Bool) (set : ClassSet) : Expr := .consume fold set set.lengths

structure Pattern where
  source : Units
  flags : Flags
  groups : Nat
  names : List (Units × Nat)
  body : Expr
  deriving DecidableEq, Repr

private def escapeLine : UInt16 → Units
  | 10 => [92, 110]
  | 13 => [92, 114]
  | 0x2028 => [92, 117, 50, 48, 50, 56]
  | _ => [92, 117, 50, 48, 50, 57]

private def escapeSource : Units → Bool → Units → Units
  | [], _, out => out.reverse
  | 92 :: c :: rest, inside, out =>
    let next := if line c.toNat then (escapeLine c).reverseAux out else c :: 92 :: out
    escapeSource rest inside next
  | c :: rest, inside, out =>
    let next := if line c.toNat then (escapeLine c).reverseAux out
      else if c == 47 && !inside then 47 :: 92 :: out else c :: out
    escapeSource rest (c == 91 || (inside && c != 93)) next

def Pattern.escapedSource (p : Pattern) : Units :=
  if p.source.isEmpty then [40, 63, 58, 41] else escapeSource p.source false []

/-- AdvanceStringIndex for callers that iterate over empty matches.
RegExp.prototype.exec itself leaves the end of an empty match unchanged. -/
def advanceStringIndex (s : Units) (index : Nat) (full : Bool) : Nat :=
  if !full then index + 1 else
    match s.drop index with
    | a :: b :: _ =>
      if 0xd800 ≤ a && a < 0xdc00 && 0xdc00 ≤ b && b < 0xe000 then index + 2 else index + 1
    | _ => index + 1

theorem advance_bounds (s : Units) (index : Nat) (full : Bool) :
    index < advanceStringIndex s index full ∧ advanceStringIndex s index full ≤ index + 2 := by
  have one : index < index + 1 ∧ index + 1 ≤ index + 2 :=
    ⟨Nat.lt_succ_self _, Nat.le_succ _⟩
  unfold advanceStringIndex
  split
  · exact one
  · split
    · split
      · exact ⟨Nat.lt_succ_of_lt one.1, Nat.le_refl _⟩
      · exact one
    · exact one

theorem char_accepts_self (full fold : Bool) (c : Nat) :
    ClassSet.accepts full fold [c] (.char c) = true := Unicode.equal_refl full fold c

example : (parseFlags (utf16 "ysumigd")).toOption.map Flags.text =
    some (utf16 "dgimsuy") := by decide +kernel
example : parseFlags (utf16 "uv") = .error .syntax := rfl
example : parseFlags (utf16 "ii") = .error .syntax := rfl

end Leaner.Source.Heap.Regex
