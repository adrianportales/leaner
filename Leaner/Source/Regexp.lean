import Leaner.Source.Operators

/-!
Boolean RegExp.prototype.test for fresh literals in UTF-16 code-unit mode
(ECMA-262 2025 §22.2). The compiler emits a Thompson automaton. Captures
cannot affect a match without backreferences, and a Boolean result does
not expose branch order, greediness, capture indices or a final lastIndex.
Every start position participates, including the boundary after the input.
-/
namespace Leaner.Source.Regexp

private def line (c : UInt16) : Bool :=
  c == 10 || c == 13 || c == 0x2028 || c == 0x2029

private def digit (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

private def word (c : UInt16) : Bool :=
  digit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95

inductive Item where
  | unit (c : UInt16)
  | range (lo hi : UInt16)
  | digits (neg : Bool)
  | spaces (neg : Bool)
  | words (neg : Bool)
  | dot (all : Bool)
  deriving Repr, DecidableEq

def Item.contains (c : UInt16) : Item → Bool
  | .unit u => c == u
  | .range lo hi => lo ≤ c && c ≤ hi
  | .digits neg => digit c != neg
  | .spaces neg => StringNumeric.isSpace c != neg
  | .words neg => word c != neg
  | .dot all => all || !line c

inductive Assertion where
  | start (multiline : Bool)
  | finish (multiline : Bool)
  | boundary (neg : Bool)
  deriving Repr, DecidableEq

def Assertion.holds (prev curr : Option UInt16) : Assertion → Bool
  | .start m => prev.isNone || (m && prev.any line)
  | .finish m => curr.isNone || (m && curr.any line)
  | .boundary neg => (prev.any word != curr.any word) != neg

inductive Instr where
  | accept
  | split (left right : Nat)
  | check (cond : Assertion) (target : Nat)
  | consume (neg : Bool) (items : List Item) (target : Nat)
  deriving Repr, DecidableEq

/-- Compact notation for the common case of a single literal. -/
def Instr.literal (c : UInt16) (target : Nat) : Instr := .consume false [.unit c] target

structure Pattern where
  start : Nat
  code : Array Instr
  deriving Repr, DecidableEq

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
private def visit (code : Array Instr) (prev curr : Option UInt16) :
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
private def scan (p : Pattern) : List UInt16 → Option UInt16 → List Nat → Bool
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

def accepts (p : Pattern) (input : List UInt16) : Bool := scan p input none []

def test (p : Pattern) (v : Value) : Except Fault Value :=
  .ok (.bool (accepts p v.text))

theorem accepts_empty (input : List UInt16) : accepts ⟨0, #[.accept]⟩ input = true := by
  cases input <;> rfl

/-- A one-code-unit literal tests membership anywhere in the input. -/
theorem accepts_unit (input : List UInt16) (c : UInt16) :
    accepts ⟨1, #[.accept, .literal c 0]⟩ input = true ↔ c ∈ input := by
  let p : Pattern := ⟨1, #[.accept, .literal c 0]⟩
  have go (prev : Option UInt16) : scan p input prev [] = true ↔ c ∈ input := by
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

/-- An empty group can repeat forever in the graph. With an empty class
as its only exit, the pattern /(?:)*[]/ always fails. -/
theorem empty_loop_fails (input : List UInt16) :
    accepts ⟨2, #[.accept, .consume false [] 0, .split 2 1]⟩ input = false := by
  let p : Pattern := ⟨2, #[.accept, .consume false [] 0, .split 2 1]⟩
  have go (prev : Option UInt16) : scan p input prev [] = false := by
    induction input generalizing prev with
    | nil => rfl
    | cons x rest ih => exact ih (some x)
  exact go none

-- /^.$/ is sensitive to line terminators, multiline anchors and the
-- number of code units, even for a well-formed surrogate pair.
private def single (multiline dotAll : Bool) : Pattern :=
  ⟨3, #[.accept, .check (.finish multiline) 0, .consume false [.dot dotAll] 1,
    .check (.start multiline) 2]⟩

example : accepts (single false false) [0xd83d, 0xde80] = false := by decide +kernel
example : accepts (single false false) [0xd83d] = true := by decide +kernel
example : accepts (single false false) [97, 10] = false := by decide +kernel
example : accepts (single true false) [97, 10] = true := by decide +kernel
example : accepts (single false true) [0x2028] = true := by decide +kernel
example : test ⟨1, #[.accept, .consume false [.digits false] 0]⟩ (.bigint 42) =
    .ok (.bool true) := rfl

end Leaner.Source.Regexp
