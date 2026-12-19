namespace Leaner.Source

/-- A deterministic machine with one successful terminal state.
Other states with no successor are stuck and cannot witness completion. -/
structure Machine (State Event : Type) where
  step : State → Option (List Event × State)
  done : State
  terminal : step done = none

namespace Machine

variable {State Event : Type}

/-- Complete finite execution, independent of the runner's step budget. -/
inductive Executes (m : Machine State Event) : State → List Event → Prop where
  | done : Executes m m.done []
  | next {s t events rest} (edge : m.step s = some (events, t))
      (tail : Executes m t rest) : Executes m s (events ++ rest)

theorem Executes.unique {m : Machine State Event} {s : State} {xs ys : List Event}
    (left : Executes m s xs) (right : Executes m s ys) : xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => rfl
    | next edge _ => rw [m.terminal] at edge; contradiction
  | next edge _ ih =>
    cases right with
    | done => rw [m.terminal] at edge; contradiction
    | next edge' tail =>
      rw [edge] at edge'
      cases edge'
      rw [ih tail]

/-- The residual state distinguishes completion from budget exhaustion.
At a stuck state even additional fuel cannot produce a successful trace. -/
def run (m : Machine State Event) : Nat → State → List Event × State
  | 0, s => ([], s)
  | fuel + 1, s =>
    match m.step s with
    | none => ([], s)
    | some (events, t) =>
      let (rest, u) := run m fuel t
      (events ++ rest, u)

theorem run_add (m : Machine State Event) (n k : Nat) (s : State) :
    run m (n + k) s =
      let (xs, t) := run m n s
      let (ys, u) := run m k t
      (xs ++ ys, u) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : m.step s with
    | none => cases k <;> simp [run, h]
    | some p =>
      obtain ⟨events, t⟩ := p
      simp [run, h, ih t, List.append_assoc]

theorem run_sound {m : Machine State Event} {n : Nat} {s : State} {xs : List Event}
    (h : run m n s = (xs, m.done)) : Executes m s xs := by
  induction n generalizing s xs with
  | zero =>
    simp [run] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done
  | succ n ih =>
    cases edge : m.step s with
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

/-- Every complete finite execution replays with a sufficient step budget.
Increasing that budget leaves the trace and terminal state unchanged. -/
theorem Executes.replay {m : Machine State Event} {s : State} {xs : List Event}
    (h : Executes m s xs) : ∃ n, ∀ k, run m (n + k) s = (xs, m.done) := by
  induction h with
  | done =>
    refine ⟨0, ?_⟩
    intro k
    cases k <;> simp [run, m.terminal]
  | next edge _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, fun k => by simp [Nat.succ_add, run, edge, hn k]⟩

end Machine
end Leaner.Source
