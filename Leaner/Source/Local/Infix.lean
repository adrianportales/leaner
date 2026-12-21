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

private def trim (xs : List Char) := xs.dropWhile space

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
private def header (bytes : List UInt8) (entry : String) : Option (List Char) := do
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

private def complete : List Char → Bool
  | ';' :: xs => match trim xs with
    | '}' :: rest => (trim rest).isEmpty
    | _ => false
  | _ => false

private def literal (xs : List Char) : Option (Nat × List Char) := do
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

private abbrev Reader := List Char → Option (BigInt.Term × List Char)

private def nonNumeric (inside : Reader) : Reader
  | 'a' :: xs => some (.first, trim xs)
  | 'b' :: xs => some (.second, trim xs)
  | '(' :: xs => do
    let (t, ')' :: rest) ← inside (trim xs) | none
    return (t, trim rest)
  | _ => none

private def primary (inside : Reader) : Reader := fun xs =>
  match literal xs with
  | some (n, rest) => some (.lit n, rest)
  | none => nonNumeric inside xs

/-- The accumulator is always the entire left operand parsed so far.
Each iteration consumes an operator, so the input length bounds the loop. -/
private def extend (p : Layer) (next : Reader) :
    Nat → BigInt.Term → Reader
  | 0, _, _ => none
  | _ + 1, left, [] => some (left, [])
  | n + 1, left, c :: xs =>
    match p.operator c with
    | none => some (left, c :: xs)
    | some op => do
      let (right, rest) ← next (trim xs)
      extend p next n (.binary op left right) rest

private def chain (n : Nat) (p : Layer) (next : Reader) : Reader := fun xs => do
  let (left, rest) ← next xs
  extend p next n left rest

/-- Recursive descent is needed only for parentheses. -/
private def expression : Nat → Reader
  | 0 => fun _ => none
  | n + 1 => chain (n + 1) .sum (chain (n + 1) .product (primary (expression n)))

def parse (bytes : List UInt8) (entry : String) : Option BigInt.Term := do
  let xs ← header bytes entry
  let (t, rest) ← expression (xs.length + 1) xs
  if complete rest then some t else none

private def Sound (level : Option Layer) (reader : Reader) : Prop :=
  ∀ {xs t rest}, reader xs = some (t, rest) → Derives level xs t rest

private theorem primary_sound {inside : Reader} (ih : Sound (some .sum) inside) :
    Sound none (primary inside) := by
  intro xs t rest h
  unfold primary at h
  split at h
  · cases h
    exact .number (by assumption)
  unfold nonNumeric at h
  split at h
  · cases h
    exact .first _
  · cases h
    exact .second _
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨⟨v, tail⟩, parsed, h⟩ := h
    split at h
    · cases h
      simp_all only [Prod.mk.injEq, and_self, true_and]
      exact .group (ih parsed)
    · contradiction
  · contradiction

private theorem extend_sound {p : Layer} {next : Reader} (ih : Sound p.operand next)
    (n : Nat) {xs left mid t rest} (hl : Derives (some p) xs left mid)
    (h : extend p next n left mid = some (t, rest)) : Derives (some p) xs t rest := by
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

private theorem chain_sound {n : Nat} {p : Layer} {next : Reader} (ih : Sound p.operand next) :
    Sound (some p) (chain n p next) := by
  intro xs t rest h
  simp only [chain, bind, Option.bind_eq_some] at h
  obtain ⟨⟨left, mid⟩, hl, h⟩ := h
  exact extend_sound ih _ (.promote (ih hl)) h

private theorem expression_sound (fuel : Nat) : Sound (some .sum) (expression fuel) := by
  induction fuel with
  | zero =>
    intro xs t rest h
    contradiction
  | succ _ ih => exact chain_sound (chain_sound (primary_sound ih))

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

/- To prove unambiguity, replay any declarative derivation with sufficiently
large nesting and chain budgets. Both candidates must then agree with one
deterministic run. The source relation below only refers to the grammar. -/
private def readLevel (n : Nat) : Option Layer → Reader
  | none => primary (expression n)
  | some .product => chain (n + 1) .product (primary (expression n))
  | some .sum => expression (n + 1)

private theorem read_chain (n : Nat) (p : Layer) :
    readLevel n (some p) = chain (n + 1) p (readLevel n p.operand) := by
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
private def Leading (q : Option Layer) (xs : List Char) (t : BigInt.Term) (rest : List Char) : Prop :=
  ∃ k, ∀ n, k ≤ n → match q with
    | none => readLevel n none xs = some (t, rest)
    | some p => ∃ m, n < m + k ∧
        readLevel n (some p) xs = extend p (readLevel n p.operand) m t rest

private theorem Leading.finished {q xs t rest} (h : Leading q xs t rest)
    (endOfLayer : boundary q rest) :
    ∃ k, ∀ n, k ≤ n → readLevel n q xs = some (t, rest) := by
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

private theorem leading {q xs t rest} (h : Derives q xs t rest) (endOfOperand : tighter q rest) :
    Leading q xs t rest := by
  induction h with
  | first xs | second xs => exact ⟨0, fun _ _ => rfl⟩
  | number h =>
    refine ⟨0, fun n _ => ?_⟩
    simp [readLevel, primary, h]
  | group h ih =>
    obtain ⟨k, read⟩ := (ih rfl).finished ⟨rfl, rfl⟩
    refine ⟨k + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    · specialize read n (by omega)
      simp [readLevel] at read
      simp [readLevel, primary, nonNumeric, read]
      rfl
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

private theorem replay {xs t rest} (h : Derives (some .sum) xs t rest)
    (endOfBody : complete rest = true) :
    ∃ k, ∀ n, k ≤ n → readLevel n (some .sum) xs = some (t, rest) := by
  unfold complete at endOfBody
  split at endOfBody
  · exact (leading h rfl).finished ⟨rfl, rfl⟩
  · contradiction

theorem Parses.unique {bytes : List UInt8} {entry : String} {t u : BigInt.Term}
    (left : Parses bytes entry t) (right : Parses bytes entry u) : t = u := by
  obtain ⟨xs, rest, hx, ht, endT⟩ := left
  obtain ⟨xs', rest', hx', hu, endU⟩ := right
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  obtain ⟨kt, runT⟩ := replay ht endT
  obtain ⟨ku, runU⟩ := replay hu endU
  have eq := (runT (kt + ku) (by omega)).symm.trans (runU _ (by omega))
  exact congrArg Prod.fst (Option.some.inj eq)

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
