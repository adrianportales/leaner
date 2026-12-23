import Lemma.Script.Eval
import Lemma.Script.Functions
import Lemma.Source.Env
import Lemma.Source.Operators

namespace Lemma.Script.Functions
open Source

inductive Kont where
  | neg
  | choose (yes no : Term)
  | right (span : Span) (op : Op) (rhs : Term)
  | apply (span : Span) (op : Op) (lhs : Value)
  | invoke (callee : Option Decl)
  | resume (caller : Env)

inductive Control where
  | ready (logs : List Print)
  | eval (term : Term) (env : Env) (stack : List Kont) (logs : List Print)
  | value (v : Value) (env : Env) (stack : List Kont) (logs : List Print)
  | threw (fault : Fault)
  | rejected (diagnostic : Diagnostic)

-- Nested f(x) = x + x can double a string on each call within the
-- step budget. Check every computed value before passing it to a caller.
def maxStringUnits := 16384

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .ready [] | .threw _ | .rejected _ => none
  | .ready (s :: logs) =>
    match host with
    | .missing => some ([], .threw .referenceError)
    | .console => some ([], .eval s.arg .empty [] logs)
  | .eval e env k logs =>
    match e with
    | .number _ n => some ([], .value (.number (.ofNat n)) env k logs)
    | .string _ units => some ([], .value (.string units) env k logs)
    | .boolean _ b => some ([], .value (.bool b) env k logs)
    | .group _ arg => some ([], .eval arg env k logs)
    | .neg _ arg => some ([], .eval arg env (.neg :: k) logs)
    | .branch _ condition yes no => some ([], .eval condition env (.choose yes no :: k) logs)
    | .binary span op l r => some ([], .eval l env (.right span op r :: k) logs)
    | .ref span name =>
      match env.read name with
      | .ok v => some ([], .value v env k logs)
      | .error err =>
        if ds.any (·.name == name) then
          some ([], .rejected ⟨.unsupported, span, "function values require direct calls"⟩)
        else some ([], .threw err)
    | .call _ name arg =>
      -- Resolve first. A parameter shadows a declaration, but even a
      -- non-callable value requires argument evaluation before TypeError.
      match env.read name with
      | .ok _ => some ([], .eval arg env (.invoke none :: k) logs)
      | .error _ =>
        match ds.find? (·.name == name) with
        | none => some ([], .threw .referenceError)
        | some d => some ([], .eval arg env (.invoke (some d) :: k) logs)
  | .value v env k logs =>
    match k with
    | .neg :: rest => some ([], .value (.bool (!v.truthy)) env rest logs)
    | .choose yes no :: rest => some ([], .eval (if v.truthy then yes else no) env rest logs)
    | .right span op r :: rest => some ([], .eval r env (.apply span op v :: rest) logs)
    | .apply span op l :: rest =>
      let fn : BinOp := match op with | .add => .add | .mul => .mul
      match binary fn l v with
      | .error err => some ([], .threw err)
      | .ok (.string units) =>
        if units.length > maxStringUnits then
          some ([], .rejected ⟨.limit, span, "string exceeds 16384 code units"⟩)
        else some ([], .value (.string units) env rest logs)
      | .ok result => some ([], .value result env rest logs)
    | .invoke none :: _ => some ([], .threw .typeError)
    | .invoke (some d) :: rest =>
      let localEnv := Env.bind d.param true (some v) .empty
      some ([], .eval d.body localEnv (.resume env :: rest) logs)
    | .resume caller :: rest => some ([], .value v caller rest logs)
    | [] =>
      match v with
      | .string units => some ([.string units], .ready logs)
      | .bool b => some ([.boolean b], .ready logs)
      | .number n => some ([.log n], .ready logs)
      | _ => some ([], .threw .typeError)

def machine (host : Host) (ds : List Decl) : Machine Control Event :=
  ⟨step host ds, .ready [], rfl⟩

/-- Once the condition has a value, selecting a branch consumes one step.
The remaining run depends only on the selected arm, even if fuel runs out. -/
theorem run_choose (host : Host) (ds : List Decl) (fuel : Nat) (v : Value)
    (env : Env) (yes no : Term) (rest : List Kont) (logs : List Print) :
    (machine host ds).run (fuel + 1) (.value v env (.choose yes no :: rest) logs) =
    (machine host ds).run fuel (.eval (if v.truthy then yes else no) env rest logs) := by
  rfl

def evaluate (host : Host) (fuel : Nat) (body : ScriptBody) : Except Diagnostic Outcome :=
  let (events, state) := (machine host body.decls).run fuel (.ready body.logs)
  match state with
  | .ready [] => .ok ⟨events, .normal⟩
  | .threw fault => .ok ⟨events, .threw fault⟩
  | .rejected d => .error d
  | _ => .ok ⟨events, .exhausted⟩

end Lemma.Script.Functions

namespace Lemma.Script

def runFileBytes (bytes : List UInt8) (host : Host) (fuel : Nat) : Except Diagnostic Outcome := do
  match ← parseFile bytes with
  | .arithmetic p => return evaluate host fuel p
  | .functions p => Functions.evaluate host fuel p

end Lemma.Script
