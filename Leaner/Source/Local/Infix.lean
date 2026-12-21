import Leaner.Source.Local.Formula

/-!
A byte reader and grammar for strict two-argument BigInt exports. There is
one return statement with a mandatory semicolon. The grammar separates
primary, multiplicative and additive expressions, and recurs at the same
precedence only on the left. No parser facts are imported from JavaScript.
-/
namespace Leaner.Source.Local.Infix

private def horizontal (c : Char) := c == ' ' || c == '\t'

private def space (c : Char) := horizontal c || c == '\r' || c == '\n'

def trim (xs : List Char) := xs.dropWhile space

private def startName (c : Char) := c.isAlpha || c == '_' || c == '$'

private def inName (c : Char) := startName c || c.isDigit

/-- Reserved words and strict binding restrictions for a module. -/
private def restricted : List String :=
  ["arguments", "await", "break", "case", "catch", "class", "const", "continue",
   "debugger", "default", "delete", "do", "else", "enum", "eval", "export",
   "extends", "false", "finally", "for", "function", "if", "implements", "import",
   "in", "instanceof", "interface", "let", "new", "null", "package", "private",
   "protected", "public", "return", "static", "super", "switch", "this", "throw",
   "true", "try", "typeof", "var", "void", "while", "with", "yield"]

def validName (name : String) : Bool :=
  name.toList.head?.any startName && name.toList.all inName && !restricted.contains name

/-- Consume a complete word, requiring a boundary even when no space is
present. For example, return1n must not be read as return and a literal. -/
private def word (name : String) (xs : List Char) : Option (List Char) := do
  guard (name.toList.isPrefixOf xs)
  let rest := xs.drop name.toList.length
  guard (!rest.head?.any inName)
  return rest

/-- Only ASCII tokens and whitespace are consumed. Each byte maps to its
own character, so a non-ASCII byte can never stand in for an ASCII token.
Retain line breaks after return so that the expression reader rejects them. -/
def header (bytes : List UInt8) (entry : String) : Option (List Char) := do
  guard (validName entry)
  let chars := bytes.map (fun b => Char.ofNat b.toNat)
  let xs ← word "export" (trim chars)
  let xs ← word "function" (trim xs)
  let xs ← word entry (trim xs)
  let '(' :: xs := trim xs | none
  let 'a' :: xs := trim xs | none
  let ',' :: xs := trim xs | none
  let 'b' :: xs := trim xs | none
  let ')' :: xs := trim xs | none
  let '{' :: xs := trim xs | none
  let xs ← word "return" (trim xs)
  return xs.dropWhile horizontal

def complete : List Char → Bool
  | ';' :: xs => match trim xs with
    | '}' :: rest => (trim rest).isEmpty
    | _ => false
  | _ => false

def literal (xs : List Char) : Option (Nat × List Char) := do
  let (digits, 'n' :: rest) := xs.span Char.isDigit | none
  let d :: tail := digits | none
  guard (d != '0' || tail.isEmpty)
  let value := digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  return (value, trim rest)

/-- No layer denotes a primary expression. -/
inductive Layer where
  | product
  | sum

def Layer.operand : Layer → Option Layer
  | .product => none
  | .sum => some .product

def Layer.operator : Layer → Char → Option BigInt.Op
  | .product, '*' => some .mul
  | .product, '/' => some .div
  | .product, '%' => some .rem
  | .sum, '+' => some .add
  | .sum, '-' => some .sub
  | _, _ => none

/-- Arithmetic precedence and grouping do not depend on how identifier
references are resolved. An atom reader handles names and literals,
leaving all parenthesized groups to the shared grammar. -/
structure Grammar (α : Type) where
  atom : List Char → Option (α × List Char)
  noGroup : ∀ xs, atom ('(' :: xs) = none
  binary : BigInt.Op → α → α → α

namespace Grammar

variable {α : Type} (g : Grammar α)

inductive Derives : Option Layer → List Char → α → List Char → Prop where
  | leaf {xs t rest} (h : g.atom xs = some (t, rest)) : Derives none xs t rest
  | group {xs t rest} (h : Derives (some .sum) (trim xs) t (')' :: rest)) :
      Derives none ('(' :: xs) t (trim rest)
  | promote {p : Layer} {xs t rest} (h : Derives p.operand xs t rest) :
      Derives (some p) xs t rest
  | binary {p : Layer} {xs l c mid op r rest}
      (left : Derives (some p) xs l (c :: mid)) (operator : p.operator c = some op)
      (right : Derives p.operand (trim mid) r rest) :
      Derives (some p) xs (g.binary op l r) rest

private abbrev Reader (α : Type) := List Char → Option (α × List Char)

private def group (inside : Reader α) : Reader α
  | '(' :: xs => do
    let (t, ')' :: rest) ← inside (trim xs) | none
    return (t, trim rest)
  | _ => none

private def primary (inside : Reader α) : Reader α := fun xs =>
  match g.atom xs with
  | some result => some result
  | none => group inside xs

/-- The accumulator is always the entire left operand parsed so far.
Each iteration consumes an operator, so the input length bounds the loop. -/
private def extend (p : Layer) (next : Reader α) :
    Nat → α → Reader α
  | 0, _, _ => none
  | _ + 1, left, [] => some (left, [])
  | n + 1, left, c :: xs =>
    match p.operator c with
    | none => some (left, c :: xs)
    | some op => do
      let (right, rest) ← next (trim xs)
      extend p next n (g.binary op left right) rest

private def chain (n : Nat) (p : Layer) (next : Reader α) : Reader α := fun xs => do
  let (left, rest) ← next xs
  extend g p next n left rest

/-- Recursive descent is needed only for parentheses. -/
def expression : Nat → Reader α
  | 0 => fun _ => none
  | n + 1 => chain g (n + 1) .sum (chain g (n + 1) .product (primary g (expression n)))

variable {g}

private def Sound (g : Grammar α) (level : Option Layer) (reader : Reader α) : Prop :=
  ∀ {xs t rest}, reader xs = some (t, rest) → Derives g level xs t rest

private theorem primary_sound {inside : Reader α} (ih : Sound g (some .sum) inside) :
    Sound g none (primary g inside) := by
  intro xs t rest h
  unfold primary at h
  split at h
  · cases h
    exact .leaf (by assumption)
  unfold group at h
  split at h
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨⟨v, tail⟩, parsed, h⟩ := h
    split at h
    · cases h
      simp_all only [Prod.mk.injEq, and_self, true_and]
      exact .group (ih parsed)
    · contradiction
  · contradiction

private theorem extend_sound {p : Layer} {next : Reader α} (ih : Sound g p.operand next)
    (n : Nat) {xs left mid t rest} (hl : Derives g (some p) xs left mid)
    (h : extend g p next n left mid = some (t, rest)) : Derives g (some p) xs t rest := by
  induction n generalizing left mid with
  | zero => contradiction
  | succ n step =>
    cases mid with
    | nil =>
      simp only [extend, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hl
    | cons c tail =>
      cases hop : p.operator c with
      | none =>
        simp only [extend, hop, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hl
      | some op =>
        simp only [extend, hop, bind, Option.bind_eq_some] at h
        obtain ⟨⟨right, after⟩, hr, h⟩ := h
        exact step (.binary hl hop (ih hr)) h

private theorem chain_sound {n : Nat} {p : Layer} {next : Reader α} (ih : Sound g p.operand next) :
    Sound g (some p) (chain g n p next) := by
  intro xs t rest h
  simp only [chain, bind, Option.bind_eq_some] at h
  obtain ⟨⟨left, mid⟩, hl, h⟩ := h
  exact extend_sound ih _ (.promote (ih hl)) h

theorem expression_sound (g : Grammar α) (fuel : Nat) : Sound g (some .sum) (expression g fuel) := by
  induction fuel with
  | zero =>
    intro xs t rest h
    contradiction
  | succ _ ih => exact chain_sound (chain_sound (primary_sound ih))

/- To prove unambiguity, replay any declarative derivation with sufficiently
large nesting and chain budgets. Both candidates must then agree with one
deterministic run. The source relation below only refers to the grammar. -/
private def readLevel (g : Grammar α) (n : Nat) : Option Layer → Reader α
  | none => primary g (expression g n)
  | some .product => chain g (n + 1) .product (primary g (expression g n))
  | some .sum => expression g (n + 1)

private theorem read_chain (n : Nat) (p : Layer) :
    readLevel g n (some p) = chain g (n + 1) p (readLevel g n p.operand) := by
  cases p <;> rfl

private def stops (p : Layer) : List Char → Prop
  | [] => True
  | c :: _ => p.operator c = none

private def boundary : Option Layer → List Char → Prop
  | none, _ => True
  | some .product, rest => stops .product rest
  | some .sum, rest => stops .product rest ∧ stops .sum rest

private def tighter : Option Layer → List Char → Prop
  | none, _ => True
  | some p, rest => boundary p.operand rest

/-- A derived prefix may be followed by more operators in its own layer.
The remaining iteration budget grows with n, so another operator can always
be accommodated by increasing the initial bound. -/
private def Leading (g : Grammar α) (q : Option Layer) (xs : List Char) (t : α)
    (rest : List Char) : Prop :=
  ∃ k, ∀ n, k ≤ n → match q with
    | none => readLevel g n none xs = some (t, rest)
    | some p => ∃ m, n < m + k ∧
        readLevel g n (some p) xs = extend g p (readLevel g n p.operand) m t rest

private theorem Leading.finished {q xs t rest} (h : Leading g q xs t rest)
    (endOfLayer : boundary q rest) :
    ∃ k, ∀ n, k ≤ n → readLevel g n q xs = some (t, rest) := by
  cases q with
  | none => exact h
  | some p =>
    have stop : stops p rest := by
      cases p with
      | product => exact endOfLayer
      | sum => exact endOfLayer.2
    obtain ⟨k, h⟩ := h
    refine ⟨k, fun n hn => ?_⟩
    obtain ⟨m, hm, eq⟩ := h n hn
    rw [eq]
    cases m with
    | zero => exfalso; omega
    | succ m =>
      cases rest with
      | nil => rfl
      | cons c rest =>
        change p.operator c = none at stop
        simp [extend, stop]

private theorem operand_boundary {p : Layer} {c op rest} (h : p.operator c = some op) :
    tighter (some p) (c :: rest) := by
  cases p with
  | product => trivial
  | sum =>
    change Layer.product.operator c = none
    unfold Layer.operator at h
    split at h <;> first | rfl | contradiction

private theorem leading {q xs t rest} (h : Derives g q xs t rest) (endOfOperand : tighter q rest) :
    Leading g q xs t rest := by
  induction h with
  | leaf h =>
    refine ⟨0, fun n _ => ?_⟩
    simp [readLevel, primary, h]
  | group h ih =>
    obtain ⟨k, read⟩ := (ih rfl).finished ⟨rfl, rfl⟩
    refine ⟨k + 1, ?_⟩
    rintro (_ | n) hn
    · exact False.elim (Nat.not_succ_le_zero _ hn)
    · specialize read n (by omega)
      simp [readLevel] at read
      simp [readLevel, primary, g.noGroup, group, read]
  | @promote p xs t rest h ih =>
    have last : boundary p.operand rest := endOfOperand
    have smaller : tighter p.operand rest := by
      cases p <;> trivial
    obtain ⟨k, read⟩ := (ih smaller).finished last
    refine ⟨k, fun n hn => ⟨n + 1, by omega, ?_⟩⟩
    rw [read_chain]
    simp [chain, read n hn]
  | @binary p xs l c mid op r rest left operator right ihl ihr =>
    obtain ⟨kl, readL⟩ := ihl (operand_boundary operator)
    have smaller : tighter p.operand rest := by
      cases p <;> trivial
    obtain ⟨kr, readR⟩ := (ihr smaller).finished endOfOperand
    refine ⟨kl + kr + 1, fun n hn => ?_⟩
    obtain ⟨m, hm, acc⟩ := readL n (by omega)
    cases m with
    | zero => exfalso; omega
    | succ m =>
      refine ⟨m, by omega, ?_⟩
      rw [acc]
      simp [extend, operator, readR n (by omega)]

/-- Two complete expression derivations ending at semicolons must agree,
including on the exact unconsumed suffix after that semicolon. -/
theorem Derives.unique {xs t u left right}
    (ht : g.Derives (some .sum) xs t (';' :: left))
    (hu : g.Derives (some .sum) xs u (';' :: right)) : t = u ∧ left = right := by
  obtain ⟨kt, runT⟩ := (leading ht rfl).finished ⟨rfl, rfl⟩
  obtain ⟨ku, runU⟩ := (leading hu rfl).finished ⟨rfl, rfl⟩
  have eq := (runT (kt + ku) (by omega)).symm.trans (runU _ (by omega))
  simpa using eq

end Grammar

/-- Derivations account for the complete consumed prefix and the exact
unconsumed suffix. A binary right operand must be from the tighter layer.
Parentheses allow an entire sum in a primary position. -/
inductive Derives : Option Layer → List Char → BigInt.Term → List Char → Prop where
  | first (xs) : Derives none ('a' :: xs) .first (trim xs)
  | second (xs) : Derives none ('b' :: xs) .second (trim xs)
  | number {xs n rest} (h : literal xs = some (n, rest)) :
      Derives none xs (.lit n) rest
  | group {xs t rest} (h : Derives (some .sum) (trim xs) t (')' :: rest)) :
      Derives none ('(' :: xs) t (trim rest)
  | promote {p : Layer} {xs t rest} (h : Derives p.operand xs t rest) :
      Derives (some p) xs t rest
  | binary {p : Layer} {xs l c mid op r rest}
      (left : Derives (some p) xs l (c :: mid)) (operator : p.operator c = some op)
      (right : Derives p.operand (trim mid) r rest) :
      Derives (some p) xs (.binary op l r) rest

private def atom (xs : List Char) : Option (BigInt.Term × List Char) :=
  match literal xs with
  | some (n, rest) => some (.lit n, rest)
  | none => match xs with
    | 'a' :: rest => some (.first, trim rest)
    | 'b' :: rest => some (.second, trim rest)
    | _ => none

private def positional : Grammar BigInt.Term := ⟨atom, fun _ => rfl, .binary⟩

private theorem Derives.generic {q xs t rest} (h : Derives q xs t rest) :
    positional.Derives q xs t rest := by
  induction h with
  | first | second => exact .leaf rfl
  | number h => exact .leaf (by simp [positional, atom, h])
  | group _ ih => exact .group ih
  | promote _ ih => exact .promote ih
  | binary _ hop _ hl hr => exact .binary hl hop hr

private theorem specializeDerivation {q xs t rest} (h : positional.Derives q xs t rest) :
    Derives q xs t rest := by
  induction h with
  | leaf h =>
    change atom _ = _ at h
    unfold atom at h
    split at h
    · cases h
      exact .number (by assumption)
    split at h
    · cases h
      exact .first _
    · cases h
      exact .second _
    · contradiction
  | group _ ih => exact .group ih
  | promote _ ih => exact .promote ih
  | binary _ hop _ hl hr => exact .binary hl hop hr

def expression := positional.expression

theorem expression_sound (fuel : Nat) {xs t rest}
    (h : expression fuel xs = some (t, rest)) : Derives (some .sum) xs t rest :=
  specializeDerivation (positional.expression_sound fuel h)

def parse (bytes : List UInt8) (entry : String) : Option BigInt.Term := do
  let xs ← header bytes entry
  let (t, rest) ← expression (xs.length + 1) xs
  if complete rest then some t else none

/-- The grammar accounts for all bytes from the first token to the final
closing brace, allowing only whitespace before and after the module. -/
def Parses (bytes : List UInt8) (entry : String) (t : BigInt.Term) : Prop :=
  ∃ xs rest, header bytes entry = some xs ∧ Derives (some .sum) xs t rest ∧ complete rest

theorem parse_sound {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    (h : parse bytes entry = some t) : Parses bytes entry t := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨xs, hh, ⟨tree, rest⟩, he, h⟩ := h
  split at h
  · cases h
    exact ⟨_, _, hh, expression_sound _ he, by assumption⟩
  · contradiction

theorem Parses.unique {bytes : List UInt8} {entry : String} {t u : BigInt.Term}
    (left : Parses bytes entry t) (right : Parses bytes entry u) : t = u := by
  obtain ⟨xs, rest, hx, ht, endT⟩ := left
  obtain ⟨xs', rest', hx', hu, endU⟩ := right
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  unfold complete at endT endU
  split at endT
  · split at endU
    · exact (ht.generic.unique hu.generic).1
    · contradiction
  · contradiction

/-- Source execution initializes the strict module, resolves its export
and calls it once with precisely two primitive BigInts. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args)
    (xs : List BigInt.Event) : Prop :=
  ∃ t, Parses bytes entry t ∧ BigInt.Observes ⟨entry, .ret t⟩ a xs

theorem byte_trace {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    (h : parse bytes entry = some t) (a : BigInt.Args) (xs : List BigInt.Event) :
    ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (t.eval a)] := by
  constructor
  · rintro ⟨other, parsed, observed⟩
    obtain rfl := parsed.unique (parse_sound h)
    exact (BigInt.trace_iff _ _ _).mp observed
  · intro eq
    exact ⟨t, parse_sound h, (BigInt.trace_iff _ _ _).mpr eq⟩

/-- Every argument pair has exactly the stated source and target traces.
The local machine accounts for the call after export resolution. -/
def Correct (bytes : List UInt8) (entry : String) (t : BigInt.Term)
    (f : List Value → Stmt) : Prop :=
  parse bytes entry = some t ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (t.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (t.eval a)])

theorem certify {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    {f : List Value → Stmt} (parsed : parse bytes entry = some t)
    (body : f = Formula.target t) : Correct bytes entry t f := by
  subst f
  exact ⟨parsed, fun a => ⟨byte_trace parsed a, Formula.local_trace t a⟩⟩

theorem Correct.grammar {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    {f : List Value → Stmt} (h : Correct bytes entry t f) : Parses bytes entry t :=
  parse_sound h.1

/-- Transfer normal results and abrupt RangeError outcomes in either
direction. The target is the generated function used in the certificate. -/
theorem Correct.call {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    {f : List Value → Stmt} (h : Correct bytes entry t f) (a : BigInt.Args)
    (r : Except Unit Int) :
    ByteTrace bytes entry a [.initialized, .resolved entry, BigInt.outcome r] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases r <;> cases t.eval a <;> simp [BigInt.outcome, bigIntEvent]

-- A line break inside the expression is allowed. Products bind tighter,
-- and a chain of subtractions groups to the left.
set_option maxRecDepth 4096 in
example : parse "export function calc(a,b){return a-b*2n\n-1n;}".toUTF8.data.toList "calc" =
    some (.binary .sub (.binary .sub .first (.binary .mul .second (.lit 2))) (.lit 1)) :=
  by decide

set_option maxRecDepth 4096 in
example : parse "\texport\r\nfunction $f_2 (a, b){return(a+b)*2n;}\n".toUTF8.data.toList "$f_2" =
    some (.binary .mul (.binary .add .first .second) (.lit 2)) := by decide

-- A line break immediately after return triggers automatic semicolon
-- insertion. The resulting two statements fall outside the grammar.
example : parse "export function f(a,b){return \t\r\n a+b;}".toUTF8.data.toList "f" = none :=
  by decide

example : parse "export function f(a,b){return1n;}".toUTF8.data.toList "f" = none := by decide

example : parse "export function eval(a,b){return a;}".toUTF8.data.toList "eval" = none :=
  by decide

end Leaner.Source.Local.Infix
