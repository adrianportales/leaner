import Lemma.Script.Eval
import Lemma.Script.Functions
import Lemma.Source.Env
import Lemma.Source.Operators

namespace Lemma.Script.Functions
open Source

inductive Kont where
  | neg
  | choose (yes no : List Stmt)
  | print (next : List Stmt)
  | discard (next : List Stmt)
  | right (span : Span) (op : Op) (rhs : Term)
  | apply (span : Span) (op : Op) (lhs : Value)
  | invoke (callee : Option Decl)
  | resume (caller : Env)

inductive Control where
  | ready (body : List Stmt) (env : Env) (stack : List Kont)
  | eval (term : Term) (env : Env) (stack : List Kont)
  | value (v : Value) (env : Env) (stack : List Kont)
  | threw (fault : Fault)
  | rejected (diagnostic : Diagnostic)

-- Nested f(x) = x + x can double a string on each call within the
-- step budget. Check every computed value before passing it to a caller.
def maxStringUnits := 16384

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .threw _ | .rejected _ => none
  | .ready [] _ (.resume caller :: rest) => some ([], .value .undefined caller rest)
  | .ready [] _ _ => none
  | .ready (stmt :: next) env k =>
    match stmt with
    | .empty _ => some ([], .ready next env k)
    | .block _ body => some ([], .ready (body ++ next) env k)
    | .branch _ condition yes no =>
      let alternatives := Kont.choose (yes :: next) (no.toList ++ next)
      some ([], .eval condition env (alternatives :: k))
    -- Return drops the current statement list. The resume frame holds the caller.
    | .ret _ none => some ([], .ready [] env k)
    | .ret _ (some e) => some ([], .eval e env k)
    | .discard _ call => some ([], .eval call env (.discard next :: k))
    | .print _ arg =>
      match host with
      | .missing => some ([], .threw .referenceError)
      | .console => some ([], .eval arg env (.print next :: k))
  | .eval e env k =>
    match e with
    | .number _ n => some ([], .value (.number (.ofNat n)) env k)
    | .string _ units => some ([], .value (.string units) env k)
    | .boolean _ b => some ([], .value (.bool b) env k)
    | .group _ arg => some ([], .eval arg env k)
    | .neg _ arg => some ([], .eval arg env (.neg :: k))
    | .binary span op l r => some ([], .eval l env (.right span op r :: k))
    | .ref span name =>
      match env.read name with
      | .ok v => some ([], .value v env k)
      | .error err =>
        if ds.any (·.name == name) then
          some ([], .rejected ⟨.unsupported, span, "function values require direct calls"⟩)
        else some ([], .threw err)
    | .call _ name arg =>
      -- Resolve first. A parameter shadows a declaration, but even a
      -- non-callable value requires argument evaluation before TypeError.
      match env.read name with
      | .ok _ => some ([], .eval arg env (.invoke none :: k))
      | .error _ =>
        match ds.find? (·.name == name) with
        | none => some ([], .threw .referenceError)
        | some d => some ([], .eval arg env (.invoke (some d) :: k))
  | .value v env k =>
    match k with
    | .neg :: rest => some ([], .value (.bool (!v.truthy)) env rest)
    | .choose yes no :: rest => some ([], .ready (if v.truthy then yes else no) env rest)
    | .right span op r :: rest => some ([], .eval r env (.apply span op v :: rest))
    | .apply span op l :: rest =>
      let fn : BinOp := match op with | .add => .add | .mul => .mul
      match binary fn l v with
      | .error err => some ([], .threw err)
      | .ok (.string units) =>
        if units.length > maxStringUnits then
          some ([], .rejected ⟨.limit, span, "string exceeds 16384 code units"⟩)
        else some ([], .value (.string units) env rest)
      | .ok result => some ([], .value result env rest)
    | .invoke none :: _ => some ([], .threw .typeError)
    | .invoke (some d) :: rest =>
      let localEnv := Env.bind d.param true (some v) .empty
      some ([], .ready d.body localEnv (.resume env :: rest))
    | .resume caller :: rest => some ([], .value v caller rest)
    | .discard next :: rest => some ([], .ready next env rest)
    | .print next :: rest =>
      let resume := Control.ready next env rest
      match v with
      | .undefined => some ([.undefined], resume)
      | .string units => some ([.string units], resume)
      | .bool b => some ([.boolean b], resume)
      | .number n => some ([.log n], resume)
      | _ => some ([], .threw .typeError)
    | [] => none

def machine (host : Host) (ds : List Decl) : Machine Control Event :=
  ⟨step host ds, .ready [] .empty [], rfl⟩

/-- Once the condition has a value, selecting a branch consumes one step.
The remaining run depends only on the selected arm, even if fuel runs out. -/
theorem run_choose (host : Host) (ds : List Decl) (fuel : Nat) (v : Value)
    (env : Env) (yes no : List Stmt) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.value v env (.choose yes no :: rest)) =
    (machine host ds).run fuel (.ready (if v.truthy then yes else no) env rest) := by
  rfl

/-- Finishing a function body restores the caller and supplies undefined. -/
theorem run_fallthrough (host : Host) (ds : List Decl) (fuel : Nat)
    (localEnv caller : Env) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.ready [] localEnv (.resume caller :: rest)) =
    (machine host ds).run fuel (.value .undefined caller rest) := by
  rfl

def evaluate (host : Host) (fuel : Nat) (script : ScriptBody) : Except Diagnostic Outcome :=
  let (events, state) := (machine host script.decls).run fuel (.ready script.body .empty [])
  match state with
  | .ready [] _ [] => .ok ⟨events, .normal⟩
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
