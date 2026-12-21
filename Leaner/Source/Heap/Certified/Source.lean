import Leaner.Source.Machine

/-!
An exact UTF-8 grammar and an independent source machine for strict
ECMAScript modules with a fresh object or a captured mutable binding.

The grammar fixes all names, scopes, punctuation and line breaks. Only
the named export is called. Arguments and arithmetic are mathematical
BigInts with sufficient resources. The update forms use the writable
own data property created by the literal. The closure forms use the
binding of n captured by the arrow. Neither reference escapes the call.

This module does not import the heap interpreter or its instruction set.
-/
namespace Leaner.Source.Heap.Certified

inductive Op where
  | add | sub | mul
  deriving DecidableEq, Repr

def Op.token : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def Op.eval : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y

inductive Amount where
  | delta
  | literal (n : Nat)
  deriving DecidableEq, Repr

def Amount.eval (a : Amount) (delta : Int) : Int :=
  match a with
  | .delta => delta
  | .literal n => n

inductive Exit where
  | normal | abrupt
  deriving DecidableEq, Repr

inductive Shape where
  | update (op : Op) (amount : Amount) (exit : Exit)
  | twice (increment : Bool)
  deriving DecidableEq, Repr

def Shape.name : Shape → String
  | .update .. => "update"
  | .twice _ => "twice"

def Shape.exit : Shape → Exit
  | .update _ _ how => how
  | .twice _ => .normal

def Shape.text : Shape → String
  | .update op amount how =>
    let (params, rhs) := match amount with
      | .delta => ("start, delta", "delta")
      | .literal n => ("start", toString n ++ "n")
    let endWord := match how with | .normal => "return" | .abrupt => "throw"
    "export function update(" ++ params ++ ") {\n" ++
    "    const box = { value: start };\n" ++
    "    const alias = box;\n" ++
    "    alias.value " ++ op.token ++ "= " ++ rhs ++ ";\n" ++
    "    " ++ endWord ++ " box.value;\n}\n"
  | .twice inc =>
    "export function twice(start) {\n" ++
    "    let n = start;\n" ++
    "    const bump = () => " ++ (if inc then "++" else "--") ++ "n;\n" ++
    "    bump();\n" ++
    "    return bump();\n}\n"

def Shape.bytes (f : Shape) : List UInt8 := f.text.toUTF8.data.toList

private def digit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57

/-- There is at most one decimal token. Decode the first digit run to
propose its value. Only a subsequent match of the whole file accepts it.
This also excludes leading zeroes, escapes and trailing declarations. -/
private def amountIn (bs : List UInt8) : Amount :=
  let ds := (bs.dropWhile (!digit ·)).takeWhile digit
  if ds.isEmpty then .delta
  else .literal (ds.foldl (fun n b => 10 * n + (b.toNat - 48)) 0)

def parse (bs : List UInt8) : Option Shape :=
  let a := amountIn bs
  let forms := [Shape.twice true, .twice false,
    .update .add a .normal, .update .sub a .normal, .update .mul a .normal,
    .update .add a .abrupt, .update .sub a .abrupt, .update .mul a .abrupt]
  forms.find? fun f => decide (bs = f.bytes)

theorem parse_exact {bs : List UInt8} {f : Shape} (h : parse bs = some f) :
    bs = f.bytes := by
  unfold parse at h
  have matched := List.find?_some h
  exact of_decide_eq_true matched

def Shape.answer (f : Shape) (start delta : Int) : Int :=
  match f with
  | .update op a _ => op.eval start (a.eval delta)
  | .twice inc => if inc then start + 2 else start - 2

namespace Spec

inductive Event where
  | initialized
  | resolved (exportName : String)
  | completed (how : Exit) (value : Int)
  deriving DecidableEq, Repr

/-- A store location denotes the sole own property of a fresh object
or a mutable lexical binding. An alias copies a location. An arrow's
environment retains a location across calls. -/
inductive State where
  | initialize (name : String) (start delta : Int)
  | resolve (name : String) (start delta : Int)
  | call (start delta : Int)
  | bindAlias (cells : List Int) (box : Nat) (op : Op) (rhs : Int)
  | assign (cells : List Int) (box alias : Nat) (op : Op) (rhs : Int)
  | readBox (cells : List Int) (box : Nat)
  | bump (cells : List Int) (captured : Nat) (inc repeatCall : Bool)
  | finish (result : Int)
  | done

def step (f : Shape) : State → Option (List Event × State)
  | .initialize name x y => some ([.initialized], .resolve name x y)
  | .resolve name x y =>
    if name = f.name then some ([.resolved name], .call x y) else none
  | .call x y =>
    match f with
    | .update op a _ => some ([], .bindAlias [x] 0 op (a.eval y))
    | .twice inc => some ([], .bump [x] 0 inc true)
  | .bindAlias cells box op rhs => some ([], .assign cells box box op rhs)
  | .assign cells box alias op rhs => do
    let old ← cells[alias]?
    return ([], .readBox (cells.set alias (op.eval old rhs)) box)
  | .readBox cells box => do return ([], .finish (← cells[box]?))
  | .bump cells captured inc again => do
    let old ← cells[captured]?
    let newValue := if inc then old + 1 else old - 1
    let updated := cells.set captured newValue
    return ([], if again then .bump updated captured inc false else .finish newValue)
  | .finish result => some ([.completed f.exit result], .done)
  | .done => none

def machine (f : Shape) : Machine State Event := ⟨step f, .done, rfl⟩

/-- The second argument is used only by the two-parameter update form. -/
def Observes (bs : List UInt8) (name : String) (x y : Int) (trace : List Event) : Prop :=
  ∃ f, parse bs = some f ∧ (machine f).Executes (.initialize name x y) trace

private theorem executes (f : Shape) (x y : Int) :
    (machine f).Executes (.initialize f.name x y)
      [.initialized, .resolved f.name, .completed f.exit (f.answer x y)] := by
  apply Machine.run_sound (n := 7)
  cases f with
  | update => rfl
  | twice inc =>
    cases inc
    · change _ = ([_, _, Event.completed _ (x - 2)], _)
      rw [show x - 2 = x - 1 - 1 by omega]
      rfl
    · change _ = ([_, _, Event.completed _ (x + 2)], _)
      rw [show x + 2 = x + 1 + 1 by omega]
      rfl

theorem trace_iff {bs : List UInt8} {f : Shape} (parsed : parse bs = some f)
    (x y : Int) (trace : List Event) :
    Observes bs f.name x y trace ↔
      trace = [.initialized, .resolved f.name, .completed f.exit (f.answer x y)] := by
  constructor
  · rintro ⟨g, hg, actual⟩
    obtain rfl := Option.some.inj (hg.symm.trans parsed)
    exact actual.unique (executes _ _ _)
  · rintro rfl
    exact ⟨f, parsed, executes f x y⟩

end Spec
end Leaner.Source.Heap.Certified
