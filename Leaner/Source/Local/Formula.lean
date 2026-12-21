import Leaner.Source

/-!
A checked module grammar for strict BigInt formulas. The reader consumes
the source bytes independently of the compiler. Only ASCII tokens occur.
Every binary expression has explicit parentheses, so the tree determines
the order of evaluation without appealing to a precedence table.
-/
namespace Leaner.Source.Local.Formula

private def operator : Char → Option BigInt.Op
  | '+' => some .add
  | '-' => some .sub
  | '*' => some .mul
  | '/' => some .div
  | '%' => some .rem
  | _ => none

/-- Decimal BigInt literals require at least one digit, no leading zero on
a multi-digit numeral, and an immediate lowercase n. -/
private def literal (input : List Char) : Option (BigInt.Term × List Char) := do
  let (digits, 'n' :: rest) := input.span Char.isDigit | none
  let first :: more := digits | none
  guard (first != '0' || more.isEmpty)
  let value := digits.foldl (fun acc d => 10 * acc + (d.toNat - '0'.toNat)) 0
  return (.lit value, rest)

/-- The depth budget starts at the length of the input. Each nested
expression consumes at least the opening parenthesis of its parent. -/
private def expression : Nat → List Char → Option (BigInt.Term × List Char)
  | 0, _ => none
  | _ + 1, 'a' :: rest => some (.first, rest)
  | _ + 1, 'b' :: rest => some (.second, rest)
  | n + 1, '(' :: rest => do
    let (l, ' ' :: token :: ' ' :: afterOp) ← expression n rest | none
    let op ← operator token
    let (r, ')' :: after) ← expression n afterOp | none
    return (.binary op l r, after)
  | _ + 1, input => literal input

/-- One complete module, including both binders and the requested export.
Names are compute followed by zero or more ASCII digits. The only possible
references in its body are the two bound parameters. -/
private def readModule (bytes : List UInt8) (entry : String) : Option BigInt.Term := do
  let stem := "compute".toList
  guard (stem.isPrefixOf entry.toList && (entry.toList.drop stem.length).all Char.isDigit)
  let header := ("export function " ++ entry ++ "(a, b) {\n    return ").toList
  let chars := bytes.map (fun b => Char.ofNat b.toNat)
  guard (header.isPrefixOf chars)
  let input := chars.drop header.length
  let (t, rest) ← expression input.length input
  guard (rest == ";\n}\n".toList)
  return t

private def text : BigInt.Term → String
  | .first => "a"
  | .second => "b"
  | .lit x => toString x ++ "n"
  | .binary op l r => "(" ++ text l ++ " " ++ op.token ++ " " ++ text r ++ ")"

/-- Independent canonical spelling of the complete module. -/
def encode (entry : String) (t : BigInt.Term) : List UInt8 :=
  ("export function " ++ entry ++ "(a, b) {\n    return " ++ text t ++ ";\n}\n").toUTF8.data.toList

def parse (bytes : List UInt8) (entry : String) : Option BigInt.Term := do
  let t ← readModule bytes entry
  if bytes = encode entry t then some t else none

theorem exact_bytes {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    (h : parse bytes entry = some t) : bytes = encode entry t := by
  unfold parse at h
  cases hr : readModule bytes entry with
  | none => simp [hr] at h
  | some tree =>
    rw [hr] at h
    change (if bytes = encode entry tree then some tree else none) = some t at h
    split at h
    · cases h
      assumption
    · contradiction

/-- Source execution is the strict module machine applied to the recovered
tree. Inputs model a single call with exactly two primitive BigInts. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args)
    (xs : List BigInt.Event) : Prop :=
  ∃ t, parse bytes entry = some t ∧ BigInt.Observes ⟨entry, .ret t⟩ a xs

theorem byte_trace {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    (h : parse bytes entry = some t) (a : BigInt.Args) (xs : List BigInt.Event) :
    ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (t.eval a)] := by
  constructor
  · rintro ⟨other, parsed, observed⟩
    obtain rfl := Option.some.inj (parsed.symm.trans h)
    exact (BigInt.trace_iff _ _ _).mp observed
  · intro eq
    exact ⟨t, h, (BigInt.trace_iff _ _ _).mpr eq⟩

/-- Match the actual generated statement tree, including parameter reads
from the call, mutable bindings and all operations. -/
def target (t : BigInt.Term) (args : List Value) : Stmt :=
  .seq (.declare "a" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "b" true (.lit (args[1]?.getD .undefined))) (.ret (term t)))

private def frame (a : BigInt.Args) : Env :=
  .bind "a" true (some (.bigint a.first))
    (.bind "b" true (some (.bigint a.second)) (.scope .empty))

private def result : Except Unit Int → Except Fault Value
  | .ok x => .ok (.bigint x)
  | .error () => .error .rangeError

/-- The compositional step covers both operands, including a fault on
either side or a zero divisor in the final operation. -/
private theorem evaluate (a : BigInt.Args) (t : BigInt.Term) :
    (term t).eval (frame a) = result (t.eval a) := by
  induction t with
  | first | second | lit => rfl
  | binary op l r hl hr =>
    rw [term, Expr.eval, hl, hr, BigInt.Term.eval]
    cases l.eval a with
    | error => rfl
    | ok x =>
      cases r.eval a with
      | error => rfl
      | ok y =>
        change binary _ (.bigint x) (.bigint y) = result (BigInt.applyOp op x y)
        cases op <;> rfl

theorem local_trace (t : BigInt.Term) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (target t [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (t.eval a)] := by
  have h : Local.Observes (target t [.bigint a.first, .bigint a.second])
      [bigIntEvent (t.eval a)] := by
    apply (observes_iff ..).mpr
    refine ⟨9, ?_⟩
    change some (machine.run 3 (.exec (frame a) (.ret (term t)) (.scope .halt))) = _
    have edge : machine.step (.exec (frame a) (.ret (term t)) (.scope .halt)) =
        some ([], match (term t).eval (frame a) with
          | .ok x => .unwind (frame a) (.returned x) (.scope .halt)
          | .error f => .unwind (frame a) (.thrown f) (.scope .halt)) := rfl
    rw [Machine.run, edge, evaluate]
    cases t.eval a <;> rfl
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

/-- Both machines complete with exactly the indicated trace for every
input, including the abrupt completion of division and remainder by zero. -/
def Correct (bytes : List UInt8) (entry : String) (t : BigInt.Term)
    (f : List Value → Stmt) : Prop :=
  parse bytes entry = some t ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (t.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (t.eval a)])

theorem certify {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    {f : List Value → Stmt} (parsed : parse bytes entry = some t)
    (body : f = target t) : Correct bytes entry t f := by
  subst f
  exact ⟨parsed, fun a => ⟨byte_trace parsed a, local_trace t a⟩⟩

/-- A caller can transfer either a normal BigInt or a range error in
either direction without reducing the expression again. -/
theorem Correct.call {bytes : List UInt8} {entry : String} {t : BigInt.Term}
    {f : List Value → Stmt} (h : Correct bytes entry t f) (a : BigInt.Args)
    (r : Except Unit Int) :
    ByteTrace bytes entry a [.initialized, .resolved entry, BigInt.outcome r] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases r <;> cases t.eval a <;> simp [BigInt.outcome, bigIntEvent]

-- A nested zero divisor propagates through the outer expression for every
-- pair of BigInt arguments.
private def quotient : BigInt.Term :=
  .binary .add .first (.binary .div .second (.lit 0))

set_option maxRecDepth 2048 in
private theorem quotient_checked :
    Correct "export function compute7(a, b) {\n    return (a + (b / 0n));\n}\n".toUTF8.data.toList
      "compute7" quotient (target quotient) := certify (by decide) rfl

example (x y : Int) (ys : List Local.Event) :
    Local.Observes (target quotient [.bigint x, .bigint y]) ys ↔ ys = [.threw .rangeError] :=
  (quotient_checked.2 ⟨x, y⟩).2 ys

example : parse "export function compute(a, b) {\n    return 01n;\n}\n".toUTF8.data.toList
    "compute" = none := by decide

example : parse "export function compute(a, b) {\n    return a;\n}\nb".toUTF8.data.toList
    "compute" = none := by decide

example : parse "export function compute(a, b) {\n    return (a + c);\n}\n".toUTF8.data.toList
    "compute" = none := by decide

end Leaner.Source.Local.Formula
