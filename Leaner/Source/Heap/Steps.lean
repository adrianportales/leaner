import Leaner.Source.Heap.Action

/-!
A lazy, structurally recursive half-open range. The standard range iterator
uses well-founded recursion, which can prevent direct kernel reduction of
an execution. Counting down from a known length also avoids allocating a
list of indices before the first observable operation.
-/
namespace Leaner.Source.Heap

structure Steps where
  count : Nat
  start : Nat := 0
  deriving Repr, DecidableEq

def steps (count : Nat) : Steps := { count }
def indices (start stop : Nat) : Steps := ⟨stop - start, start⟩

variable {m : Type → Type} {α : Type}

private def Steps.loop [Monad m] (f : Nat → α → m (ForInStep α)) :
    Nat → Nat → α → m α
  | 0, _, acc => pure acc
  | remaining + 1, i, acc => do
    match ← f i acc with
    | .done value => return value
    | .yield next => loop f remaining (i + 1) next

instance : ForIn m Steps Nat where
  forIn range init step := Steps.loop step range.count range.start init

/-- Equality of the entire monadic action preserves all effects, failures
and early exits, including suspended heap requests. -/
theorem Steps.forIn_eq [Monad m] (s : Steps) (init : α) (f : Nat → α → m (ForInStep α)) :
    forIn s init f = forIn (List.range' s.start s.count) init f := by
  obtain ⟨count, start⟩ := s
  change Steps.loop f count start init = forIn (List.range' start count) init f
  induction count generalizing start init with
  | zero => rfl
  | succ count ih =>
    simp only [loop, List.range'_succ, List.forIn_cons, ih]
    congr 1

theorem steps_eq [Monad m] (count : Nat) (init : α) (f : Nat → α → m (ForInStep α)) :
    forIn (steps count) init f = forIn (List.range count) init f := by
  rw [Steps.forIn_eq, List.range_eq_range']
  rfl

theorem indices_empty [Monad m] {start stop : Nat} (h : stop ≤ start)
    (init : α) (f : Nat → α → m (ForInStep α)) : forIn (indices start stop) init f = pure init := by
  rw [Steps.forIn_eq]
  simp [indices, Nat.sub_eq_zero_of_le h]

example (c : Context) (id : Nat) :
    (forIn (indices 3 0x1fffffffffffff) () (fun i _ => do
      discard <| getKey id (.index i)
      return .done ()) : Eval Unit) c =
    .suspend (.get id (.index 3) (.obj id)) c
      (fun r ctx => match r with
        | .ok (.value _) => .ok () ctx
        | .ok _ => .error (.blocked "expected a value") ctx
        | .error e => .error e ctx) := by
  change Progress.suspend _ _ _ = _
  congr 1
  funext r ctx
  cases r with
  | error => rfl
  | ok reply => cases reply <;> rfl

end Leaner.Source.Heap
