import Leaner.Source.Syntax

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
  | .convert b k => some ([], .logicalNot b k) -- ToBoolean on Boolean
  | .logicalNot b k => some ([], .returnStmt (!b) k)
  | .returnStmt b k => some ([], .returning b k)
  | .returning b .callAgain => some ([.normal b], .call b .finish)
  | .returning b .finish => some ([.normal b], .done)
  | .done => none

/-- Complete finite execution, independent of the runner's step budget. -/
inductive Executes (m : Module) : State → List Event → Prop where
  | done : Executes m .done []
  | next {s t events rest} (edge : step m s = some (events, t))
      (tail : Executes m t rest) : Executes m s (events ++ rest)

theorem Executes.unique {m : Module} {s : State} {xs ys : List Event}
    (left : Executes m s xs) (right : Executes m s ys) : xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => rfl
    | next edge _ => contradiction
  | next edge _ ih =>
    cases right with
    | done => contradiction
    | next edge' tail =>
      rw [edge] at edge'
      cases edge'
      rw [ih tail]

/-- The residual state distinguishes completion from budget exhaustion.
At a stuck state even additional fuel cannot produce a successful trace. -/
def run (m : Module) : Nat → State → List Event × State
  | 0, s => ([], s)
  | fuel + 1, s =>
    match step m s with
    | none => ([], s)
    | some (events, t) =>
      let (rest, u) := run m fuel t
      (events ++ rest, u)

theorem run_add (m : Module) (n k : Nat) (s : State) :
    run m (n + k) s =
      let (xs, t) := run m n s
      let (ys, u) := run m k t
      (xs ++ ys, u) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : step m s with
    | none => cases k <;> simp [run, h]
    | some p =>
      obtain ⟨events, t⟩ := p
      simp [run, h, ih t, List.append_assoc]

theorem run_sound {m : Module} {n : Nat} {s : State} {xs : List Event}
    (h : run m n s = (xs, .done)) : Executes m s xs := by
  induction n generalizing s xs with
  | zero =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done
  | succ n ih =>
    cases edge : step m s with
    | none =>
      simp [run, edge] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done
    | some p =>
      obtain ⟨events, t⟩ := p
      generalize hu : run m n t = result
      obtain ⟨rest, u⟩ := result
      simp [run, edge, hu] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .next edge (ih hu)

/-- Three module transitions followed by six transitions per call. -/
theorem two_calls (m : Module) (bound : m.operand = m.parameter) (b : Bool) :
    Executes m (.initialize m.name b)
      [.initialized, .resolved m.name, .normal (!b), .normal b] := by
  apply run_sound (n := 15)
  simp [run, step, bound]

end Leaner.Source
