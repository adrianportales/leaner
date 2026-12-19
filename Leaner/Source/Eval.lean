import Leaner.Source.Machine
import Leaner.Source.Syntax
import Leaner.Source.Value

/-!
Source semantics for the strict, single-export Boolean fragment of ECMA-262
2025. The entry protocol fixes one fresh realm, an undefined receiver, one
primitive Boolean argument and two ordinary calls. There are no imports,
host hooks or top-level statements other than the declaration. The one
module binding is immutable during this protocol, so the linked module
itself represents the environment. See specs/coverage/profile.json.
-/
namespace Leaner.Source

/-- Internal parameter writes and return completions are not visible effects.
The last two labels make absence of visible writes and external events part
of trace equality. This fragment has no rules that issue either label. -/
inductive Event where
  | initialized
  | resolved (name : String)
  | normal (value : Bool)
  | visibleWrite (name : String)
  | external (name : String)
  deriving Repr, DecidableEq

inductive Continuation where
  | callAgain
  | finish
  deriving Repr, DecidableEq

structure Binding where
  name : String
  value : Bool
  deriving Repr, DecidableEq

/-- Control states before and after the ordinary call boundary are distinct:
a return completion in the body becomes a normal completion at the caller. -/
inductive State where
  | initialize (entry : String) (input : Bool)
  | evaluate (entry : String) (input : Bool)
  | resolve (entry : String) (input : Bool)
  | call (arg : Bool) (k : Continuation)
  | read (cell : Binding) (k : Continuation)
  | convert (value : Bool) (k : Continuation)
  | logicalNot (value : Bool) (k : Continuation)
  | returnStmt (value : Bool) (k : Continuation)
  | returning (value : Bool) (k : Continuation)
  | done
  deriving Repr, DecidableEq

/-- One source step. A failed export lookup or an unbound operand is outside
the protocol. Neither admits a successful execution or an invented JS result. -/
def step (m : Module) : State → Option (List Event × State)
  | .initialize name b => some ([], .evaluate name b)
  | .evaluate name b => some ([.initialized], .resolve name b)
  | .resolve name b =>
    if name = m.name then some ([.resolved name], .call b .callAgain) else none
  | .call b k => some ([], .read ⟨m.parameter, b⟩ k)
  | .read cell k =>
    if m.operand = cell.name then some ([], .convert cell.value k) else none
  | .convert b k => some ([], .logicalNot (Value.bool b).truthy k)
  | .logicalNot b k => some ([], .returnStmt (!b) k)
  | .returnStmt b k => some ([], .returning b k)
  | .returning b .callAgain => some ([.normal b], .call b .finish)
  | .returning b .finish => some ([.normal b], .done)
  | .done => none

/-- Instantiate the shared runner with the strict Boolean call protocol. -/
def machine (m : Module) : Machine State Event := ⟨step m, .done, rfl⟩

abbrev Executes (m : Module) := Machine.Executes (machine m)

theorem Executes.done {m : Module} : Executes m .done [] :=
  Machine.Executes.done

theorem Executes.next {m : Module} {s t : State} {events rest : List Event}
    (edge : step m s = some (events, t)) (tail : Executes m t rest) :
    Executes m s (events ++ rest) :=
  Machine.Executes.next edge tail

theorem Executes.unique {m : Module} {s : State} {xs ys : List Event}
    (left : Executes m s xs) (right : Executes m s ys) : xs = ys :=
  Machine.Executes.unique left right

abbrev run (m : Module) := Machine.run (machine m)

theorem run_add (m : Module) (n k : Nat) (s : State) :
    run m (n + k) s =
      let (xs, t) := run m n s
      let (ys, u) := run m k t
      (xs ++ ys, u) :=
  Machine.run_add (machine m) n k s

theorem run_sound {m : Module} {n : Nat} {s : State} {xs : List Event}
    (h : run m n s = (xs, .done)) : Executes m s xs :=
  Machine.run_sound h

/-- Three module transitions followed by six transitions per call. -/
theorem two_calls (m : Module) (bound : m.operand = m.parameter) (b : Bool) :
    Executes m (.initialize m.name b)
      [.initialized, .resolved m.name, .normal (!b), .normal b] := by
  apply run_sound (n := 15)
  simp [run, Machine.run, machine, step, bound, Value.truthy]

end Leaner.Source
