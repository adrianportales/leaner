import Lemma.Source.Value

/-!
Declarative bindings for strict local execution (ECMA-262 2025 §9.1).
A scope delimiter ends a frame. A cell with no value is in its temporal
dead zone, distinct from a cell initialized to the JS value `undefined`.
This stack represents uncaptured locals. No closure outlives its frame.
-/
namespace Lemma.Source

-- Reduced operations use primitive values. The file machine also stores
-- aggregate data, with the same initialization, update and lookup rules.
inductive Env (α : Type := Value) where
  | empty
  | scope (outer : Env α)
  | bind (name : String) (writable : Bool) (value : Option α) (rest : Env α)
  /-- Private dense data, addressed only by compiler-generated names.
  This cell never participates in source identifier resolution. -/
  | vector (name : String) (values : List α) (rest : Env α)
  deriving Repr, DecidableEq

namespace Env

variable {α : Type}

/-- The static check rejects duplicate names before entry. Instantiate all
bindings before any initializer runs. True denotes let, false denotes const. -/
def enter (env : Env α) (decls : List (String × Bool)) : Env α :=
  decls.foldr (fun d rest => .bind d.1 d.2 none rest) (.scope env)

def leave : Env α → Env α
  | .empty => .empty
  | .scope outer => outer
  | .bind _ _ _ rest => rest.leave
  | .vector _ _ rest => rest.leave

def read (env : Env α) (name : String) : Except Fault α :=
  match env with
  | .empty => .error .referenceError
  | .scope outer => outer.read name
  | .vector _ _ rest => rest.read name
  | .bind key _ cell rest =>
    if key = name then
      match cell with
      | none => .error .referenceError
      | some value => .ok value
    else rest.read name

/-- Initialization is confined to this frame. Assignment follows outer
links only on a miss. An uninitialized shadow stops both reads and writes. -/
def update (env : Env α) (name : String) (v : α) (initializing : Bool) : Except Fault (Env α) :=
  match env with
  | .empty => .error .referenceError
  | .scope outer =>
    if initializing then .error .referenceError
    else Except.map .scope (outer.update name v false)
  | .vector key values rest =>
    Except.map (.vector key values) (rest.update name v initializing)
  | .bind key writable cell rest =>
    if key = name then
      match cell with
      | none =>
        if initializing then .ok (.bind key writable (some v) rest)
        else .error .referenceError
      | some _ =>
        if initializing || !writable then .error .typeError
        else .ok (.bind key writable (some v) rest)
    else Except.map (.bind key writable cell) (rest.update name v initializing)

def init (env : Env α) (name : String) (v : α) := env.update name v true

def write (env : Env α) (name : String) (v : α) := env.update name v false

@[simp] theorem leave_enter (env : Env α) (decls : List (String × Bool)) :
    (env.enter decls).leave = env := by
  induction decls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem read_enter (env : Env α) (decls : List (String × Bool)) (name : String) :
    (env.enter decls).read name =
      if name ∈ decls.map Prod.fst then .error .referenceError else env.read name := by
  induction decls with
  | nil => simp [enter, read]
  | cons d ds ih =>
    change (Env.bind d.1 d.2 none (env.enter ds)).read name = _
    by_cases h : d.1 = name
    · simp [read, h]
    · simp [read, ih, h, Ne.symm h]

variable {env next : Env α} {name : String} {v : α}

/-- A successful update changes exactly the visible binding of its name. -/
theorem read_update {initializing : Bool} (h : env.update name v initializing = .ok next)
    (query : String) :
    next.read query = if name = query then .ok v else env.read query := by
  induction env generalizing next with
  | empty => contradiction
  | scope outer ih =>
    cases initializing with
    | true => contradiction
    | false =>
      cases he : outer.update name v false <;> simp [update, he, Except.map] at h
      subst next
      simp only [read]
      exact ih he
  | vector key values rest ih =>
    cases he : rest.update name v initializing <;> simp [update, he, Except.map] at h
    subst next
    simp only [read]
    exact ih he
  | bind key writable cell rest ih =>
    by_cases hk : key = name
    · subst key
      cases cell <;> cases initializing <;> cases writable <;>
        simp [update] at h <;> subst next <;> by_cases eq : name = query <;> simp [read, eq]
    · cases he : rest.update name v initializing <;> simp [update, hk, he, Except.map] at h
      subst next
      by_cases heq : key = query
      · subst query
        simp [read, Ne.symm hk]
      · simp [read, heq, ih he]

theorem read_write (h : env.write name v = .ok next) : next.read name = .ok v :=
  by simpa using read_update h name

theorem read_init (h : env.init name v = .ok next) : next.read name = .ok v :=
  by simpa using read_update h name

-- Initialization cannot accidentally target the enclosing scope. Assignment
-- to an unshadowed outer binding survives leaving the inner block.
private def outer : Env := bind "x" true (some (.bigint 9)) (scope empty)
private def inner := outer.enter [("x", false)]

example : (outer.enter []).init "x" .undefined = .error .referenceError := rfl
example : (outer.enter []).write "x" (.bool true) =
    .ok (scope (bind "x" true (some (.bool true)) (scope empty))) := rfl
example : (empty : Env).write "x" (.bool true) = .error .referenceError := rfl
example : inner.read "x" = .error .referenceError := rfl
example : inner.write "x" .undefined = .error .referenceError := rfl

private def initialized := bind "x" false (some .undefined) (scope outer)

example : inner.init "x" .undefined = .ok initialized := rfl
example : initialized.read "x" = .ok .undefined := rfl
example : initialized.write "x" (.number .zero) = .error .typeError := rfl
example : initialized.leave.read "x" = .ok (.bigint 9) := rfl

end Env
end Lemma.Source
