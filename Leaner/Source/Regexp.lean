import Leaner.Source.Operators

/-!
Boolean RegExp.prototype.test for fresh literals (ECMA-262 2025 §22.2).
The compiler emits a Thompson automaton. Captures
cannot affect a match without backreferences, and a Boolean result does
not expose branch order, greediness, capture indices or a final lastIndex.
Every boundary participates, including the one after the input. The compiler
guards a sticky pattern with an absolute start assertion. It closes insensitive
character classes under the applicable Unicode 16.0 canonicalization before
negation. Only the word assertions and word escapes need an additional mode.
-/
namespace Leaner.Source.Regexp

private def line (c : Nat) : Bool :=
  c == 10 || c == 13 || c == 0x2028 || c == 0x2029

private def digit (c : Nat) : Bool := 48 ≤ c && c ≤ 57

private def word (c : Nat) : Bool :=
  digit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

-- Long s and the Kelvin sign are the only extra WordCharacters under
-- Unicode simple folding. The table generator checks this exhaustively.
private def foldedWord (c : Nat) : Bool :=
  word c || c == 0x17f || c == 0x212a

inductive Item where
  | unit (c : Nat)
  | range (lo hi : Nat)
  | digits (neg : Bool)
  | spaces (neg : Bool)
  | words (neg : Bool)
  | foldedWords (neg : Bool)
  | dot (all : Bool)
  deriving Repr, DecidableEq

def Item.contains (c : Nat) : Item → Bool
  | .unit u => c == u
  | .range lo hi => lo ≤ c && c ≤ hi
  | .digits neg => digit c != neg
  | .spaces neg => (c < 0x10000 && StringNumeric.isSpace c.toUInt16) != neg
  | .words neg => word c != neg
  | .foldedWords neg => foldedWord c != neg
  | .dot all => all || !line c

inductive Assertion where
  | start (multiline : Bool)
  | finish (multiline : Bool)
  | boundary (neg : Bool)
  | foldedBoundary (neg : Bool)
  deriving Repr, DecidableEq

def Assertion.holds (prev curr : Option Nat) : Assertion → Bool
  | .start m => prev.isNone || (m && prev.any line)
  | .finish m => curr.isNone || (m && curr.any line)
  | .boundary neg => (prev.any word != curr.any word) != neg
  | .foldedBoundary neg => (prev.any foldedWord != curr.any foldedWord) != neg

inductive Instr where
  | accept
  | split (left right : Nat)
  | check (cond : Assertion) (target : Nat)
  | consume (neg : Bool) (items : List Item) (target : Nat)
  deriving Repr, DecidableEq

/-- Compact notation for the common case of a single literal. -/
def Instr.literal (c : Nat) (target : Nat) : Instr := .consume false [.unit c] target

structure Pattern where
  withMode ::
  start : Nat
  code : Array Instr
  unicode : Bool
  deriving Repr, DecidableEq

/-- The original code-unit constructor for generated programs. -/
abbrev Pattern.mk (start : Nat) (code : Array Instr) : Pattern :=
  .withMode start code false

/-- In both Unicode modes a well-formed pair occupies one input position. -/
abbrev Pattern.codePoints (start : Nat) (code : Array Instr) : Pattern :=
  .withMode start code true

private theorem inBounds {seen : Array Bool} {pc : Nat} (h : seen[pc]? = some false) :
    pc < seen.size := by
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp h
  exact lt

private theorem mark {seen : Array Bool} {pc : Nat} (h : seen[pc]? = some false) :
    (seen.set pc true (inBounds h)).count false + 1 = seen.count false := by
  have pos := Array.count_pos_iff.mpr (Array.mem_iff_getElem?.mpr ⟨pc, h⟩)
  obtain ⟨lt, fresh⟩ := Array.getElem?_eq_some_iff.mp h
  rw [Array.count_set]
  simp [fresh, Nat.sub_add_cancel pos]

private inductive Step where
  | found
  | advance (active : List Nat)

-- Each pop removes a pending instruction. Each previously unseen site
-- can enqueue at most two instructions at this boundary. The last argument
-- proves the work bound through every recursive call, including cycles of
-- empty alternatives. No run can exhaust its budget with work left over.
private def visit (code : Array Instr) (prev curr : Option Nat) :
    (budget : Nat) → (todo : List Nat) → (seen : Array Bool) → List Nat →
    todo.length + 2 * seen.count false ≤ budget → Step
  | _, [], _, next, _ => .advance next
  | 0, _ :: _, _, _, h => False.elim (by simp only [List.length_cons] at h; omega)
  | k + 1, pc :: rest, seen, next, h =>
    have short : rest.length + 2 * seen.count false ≤ k := by
      simp only [List.length_cons] at h
      omega
    if fresh : seen[pc]? = some false then
      let marked := seen.set pc true (inBounds fresh)
      have room : rest.length + 2 + 2 * marked.count false ≤ k := by
        have : marked.count false + 1 = seen.count false := mark fresh
        omega
      match code[pc]? with
      | some .accept => .found
      | some (.split a b) =>
        visit code prev curr k (a :: b :: rest) marked next room
      | some (.check cond target) =>
        let work := if cond.holds prev curr then target :: rest else rest
        visit code prev curr k work marked next (by
          dsimp [work]
          split
          · rw [List.length_cons]; omega
          · omega)
      | some (.consume neg items target) =>
        let pass := curr.any (fun c => items.any (Item.contains c) != neg)
        let out := if pass then target :: next else next
        visit code prev curr k rest marked out (by omega)
      | none => visit code prev curr k rest marked next (by omega)
    else visit code prev curr k rest seen next short

-- Add a new start alongside existing candidates at each boundary. Scanning
-- is linear in input length for a fixed program, with space for two frontiers.
private def scan (p : Pattern) : List Nat → Option Nat → List Nat → Bool
  | input, prev, active =>
    let todo := p.start :: active
    let seen := Array.replicate p.code.size false
    match visit p.code prev input.head? (todo.length + 2 * p.code.size) todo seen []
        (by simp [seen]) with
    | .found => true
    | .advance next =>
      match input with
      | [] => false
      | c :: rest => scan p rest (some c) next

/-- Decode UTF-16 without replacing isolated surrogate code units. -/
def decode : List UInt16 → List Nat → List Nat
  | [], acc => acc.reverse
  | [c], acc => (c.toNat :: acc).reverse
  | a :: b :: rest, acc =>
    if 0xd800 ≤ a && a < 0xdc00 && 0xdc00 ≤ b && b < 0xe000 then
      let cp := 0x10000 + (a.toNat - 0xd800) * 1024 + (b.toNat - 0xdc00)
      decode rest (cp :: acc)
    else decode (b :: rest) (a.toNat :: acc)

def accepts (p : Pattern) (input : List UInt16) : Bool :=
  scan p (if p.unicode then decode input [] else input.map UInt16.toNat) none []

def test (p : Pattern) (v : Value) : Except Fault Value :=
  .ok (.bool (accepts p v.text))

theorem accepts_empty (input : List UInt16) : accepts (.mk 0 #[.accept]) input = true := by
  cases input <;> rfl

private theorem scan_literal (input : List Nat) (c : Nat) (mode : Bool) :
    scan (.withMode 1 #[.accept, .literal c 0] mode) input none [] = true ↔ c ∈ input := by
  let p : Pattern := .withMode 1 #[.accept, .literal c 0] mode
  have go (prev : Option Nat) : scan p input prev [] = true ↔ c ∈ input := by
    induction input generalizing prev with
    | nil =>
      change false = true ↔ c ∈ []
      simp
    | cons x rest ih =>
      change scan p rest (some x)
        (if [Item.unit c].any (Item.contains x) != false then [0] else []) = true ↔ _
      have check : ([Item.unit c].any (Item.contains x) != false) = true ↔ x = c := by
        simp [Item.contains]
      simp only [check]
      by_cases h : x = c
      · subst x
        rw [if_pos rfl]
        cases rest <;> exact iff_of_true rfl List.mem_cons_self
      · rw [if_neg h, ih]
        simp [Ne.symm h]
  exact go none

/-- A one-code-unit literal tests membership anywhere in the input. -/
theorem accepts_unit (input : List UInt16) (c : UInt16) :
    accepts (.mk 1 #[.accept, .literal c.toNat 0]) input = true ↔ c ∈ input := by
  change scan _ (input.map UInt16.toNat) none [] = true ↔ _
  rw [Pattern.mk, scan_literal]
  simp [UInt16.toNat_inj]

/-- A Unicode literal cannot start at the trailing half of a pair. -/
theorem accepts_point (input : List UInt16) (c : Nat) :
    accepts (.codePoints 1 #[.accept, .literal c 0]) input = true ↔ c ∈ decode input [] :=
  scan_literal _ _ true

/-- A fresh sticky literal can succeed only at the first input position.
This includes the code-point mode where that position can span two units. -/
theorem accepts_sticky (input : List UInt16) (c : Nat) (unicode : Bool) :
    accepts (.withMode 2 #[.accept, .literal c 0, .check (.start false) 1] unicode)
        input = true ↔
      (if unicode then decode input [] else input.map UInt16.toNat).head? = some c := by
  let p : Pattern := .withMode 2 #[.accept, .literal c 0, .check (.start false) 1] unicode
  have dead (rest : List Nat) (prev : Nat) : scan p rest (some prev) [] = false := by
    induction rest generalizing prev with
    | nil => rfl
    | cons x xs ih => exact ih x
  let points := if unicode then decode input [] else input.map UInt16.toNat
  change scan p points none [] = true ↔ points.head? = some c
  cases points with
  | nil =>
    change false = true ↔ none = some c
    simp
  | cons x xs =>
    change scan p xs (some x)
      (if [Item.unit c].any (Item.contains x) != false then [0] else []) = true ↔ _
    have check : ([Item.unit c].any (Item.contains x) != false) = true ↔ x = c := by
      simp [Item.contains]
    simp only [check]
    by_cases h : x = c
    · subst x
      rw [if_pos rfl]
      cases xs <;> exact iff_of_true rfl rfl
    · rw [if_neg h, dead]
      simp [h]

/-- An empty group can repeat forever in the graph. With an empty class
as its only exit, the pattern /(?:)*[]/ always fails. -/
theorem empty_loop_fails (input : List UInt16) :
    accepts (.mk 2 #[.accept, .consume false [] 0, .split 2 1]) input = false := by
  let p : Pattern := .mk 2 #[.accept, .consume false [] 0, .split 2 1]
  have go (prev : Option Nat) : scan p (input.map UInt16.toNat) prev [] = false := by
    induction input generalizing prev with
    | nil => rfl
    | cons x rest ih => exact ih (some x.toNat)
  exact go none

-- /^.$/ is sensitive to line terminators, multiline anchors and the
-- number of code units, even for a well-formed surrogate pair.
private def single (multiline dotAll : Bool) : Pattern :=
  .mk 3 #[.accept, .check (.finish multiline) 0, .consume false [.dot dotAll] 1,
    .check (.start multiline) 2]

example : accepts (single false false) [0xd83d, 0xde80] = false := by decide +kernel
example : accepts (single false false) [0xd83d] = true := by decide +kernel
example : accepts (single false false) [97, 10] = false := by decide +kernel
example : accepts (single true false) [97, 10] = true := by decide +kernel
example : accepts (single false true) [0x2028] = true := by decide +kernel
example : test (.mk 1 #[.accept, .consume false [.digits false] 0]) (.bigint 42) =
    .ok (.bool true) := rfl

example : accepts { single false false with unicode := true } [0xd83d, 0xde80] = true :=
  by decide +kernel
example : accepts (.codePoints 1 #[.accept, .literal 0xde80 0]) [0xd83d, 0xde80] = false :=
  by decide +kernel
example : accepts (.codePoints 1 #[.accept, .literal 0xde80 0]) [0xde80] = true :=
  by decide +kernel
example : Item.contains 0x10020 (.spaces false) = false := rfl
example : Assertion.holds none (some 0x017f) (.foldedBoundary false) = true := rfl
example : Assertion.holds none (some 0x212a) (.boundary false) = false := rfl

end Leaner.Source.Regexp
