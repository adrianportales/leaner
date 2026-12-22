import Lemma.Script.Eval
import Lemma.Script.Functions
import Lemma.Source.Env

namespace Lemma.Script.Functions
open Source

inductive Kont where
  | neg
  | right (op : Op) (rhs : Term)
  | apply (op : Op) (lhs : Value)
  | invoke (callee : Option Decl)
  | resume (caller : Env)

inductive Control where
  | ready (logs : List Print)
  | eval (term : Term) (env : Env) (stack : List Kont) (logs : List Print)
  | value (v : Value) (env : Env) (stack : List Kont) (logs : List Print)
  | threw (fault : Fault)
  | unsupported (span : Span)

-- Only Numbers and Booleans can be produced by this grammar.
private def numeric : Value → Option JS.Number
  | .number n => some n
  | .bool b => some (.ofNat (if b then 1 else 0))
  | _ => none

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .ready [] | .threw _ | .unsupported _ => none
  | .ready (s :: logs) =>
    match host with
    | .missing => some ([], .threw .referenceError)
    | .console => some ([], .eval s.arg .empty [] logs)
  | .eval e env k logs =>
    match e with
    | .number _ n => some ([], .value (.number (.ofNat n)) env k logs)
    | .boolean _ b => some ([], .value (.bool b) env k logs)
    | .group _ arg => some ([], .eval arg env k logs)
    | .neg _ arg => some ([], .eval arg env (.neg :: k) logs)
    | .binary _ op l r => some ([], .eval l env (.right op r :: k) logs)
    | .ref span name =>
      match env.read name with
      | .ok v => some ([], .value v env k logs)
      | .error err =>
        if ds.any (·.name == name) then some ([], .unsupported span)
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
    | .right op r :: rest => some ([], .eval r env (.apply op v :: rest) logs)
    | .apply op l :: rest =>
      match numeric l, numeric v with
      | some x, some y => some ([], .value (.number (applyOp op x y)) env rest logs)
      | _, _ => some ([], .threw .typeError)
    | .invoke none :: _ => some ([], .threw .typeError)
    | .invoke (some d) :: rest =>
      let localEnv := Env.bind d.param true (some v) .empty
      some ([], .eval d.body localEnv (.resume env :: rest) logs)
    | .resume caller :: rest => some ([], .value v caller rest logs)
    | [] =>
      match v with
      | .bool b => some ([.boolean b], .ready logs)
      | .number n => some ([.log n], .ready logs)
      | _ => some ([], .threw .typeError)

def machine (host : Host) (ds : List Decl) : Machine Control Event :=
  ⟨step host ds, .ready [], rfl⟩

def evaluate (host : Host) (fuel : Nat) (body : ScriptBody) : Except Diagnostic Outcome :=
  let (events, state) := (machine host body.decls).run fuel (.ready body.logs)
  match state with
  | .ready [] => .ok ⟨events, .normal⟩
  | .threw fault => .ok ⟨events, .threw fault⟩
  | .unsupported span => .error ⟨.unsupported, span, "function values require direct calls"⟩
  | _ => .ok ⟨events, .exhausted⟩

end Lemma.Script.Functions

namespace Lemma.Script

def runFileBytes (bytes : List UInt8) (host : Host) (fuel : Nat) : Except Diagnostic Outcome := do
  match ← parseFile bytes with
  | .arithmetic p => return evaluate host fuel p
  | .functions p => Functions.evaluate host fuel p

end Lemma.Script
