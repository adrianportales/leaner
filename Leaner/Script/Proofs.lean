import Leaner.Script.Eval

/-!
Normal execution of a script includes successful parsing. It has no
fuel parameter. Only the ready state with no statements left can finish
a derivation. The evaluator can also report a throw or a partial trace.
-/
namespace Leaner.Script

def Executes (bytes : List UInt8) (host : Host) (events : List Event) : Prop :=
  ∃ program, parse bytes = .ok program ∧
    (machine host).Executes (.ready program) events

variable {bytes : List UInt8} {host : Host} {events : List Event} {fuel : Nat}

theorem evaluate_sound {program : Program}
    (h : evaluate host fuel program = ⟨events, .normal⟩) :
    (machine host).Executes (.ready program) events := by
  unfold evaluate at h
  generalize hr : (machine host).run fuel (.ready program) = result at h
  obtain ⟨observed, state⟩ := result
  cases state with
  | ready rest =>
    cases rest with
    | nil =>
      have same : observed = events := congrArg Outcome.events h
      subst observed
      exact Source.Machine.run_sound hr
    | cons => simp at h
  | _ => simp at h

/-- A successful bounded run proves a complete trace for these exact bytes. -/
theorem run_sound (h : (run bytes host fuel).toOption = some ⟨events, .normal⟩) :
    Executes bytes host events := by
  unfold run at h
  cases hp : parse bytes with
  | error e => rw [hp] at h; contradiction
  | ok p =>
    rw [hp] at h
    exact ⟨p, hp, evaluate_sound (Option.some.inj h)⟩

theorem Executes.exact_trace (h : Executes bytes host events) (other : List Event) :
    Executes bytes host other ↔ other = events := by
  constructor
  · rintro ⟨p, hp, actual⟩
    obtain ⟨q, hq, expected⟩ := h
    rw [hp] at hq
    cases hq
    exact actual.unique expected
  · rintro rfl
    exact h

/-- Every complete trace replays unchanged once the budget is sufficient. -/
theorem Executes.replay (h : Executes bytes host events) :
    ∃ n, ∀ k, (run bytes host (n + k)).toOption = some ⟨events, .normal⟩ := by
  obtain ⟨p, parsed, complete⟩ := h
  obtain ⟨n, enough⟩ := complete.replay
  refine ⟨n, fun k => ?_⟩
  unfold run
  rw [parsed]
  change some (evaluate host (n + k) p) = _
  unfold evaluate
  rw [enough k]
  rfl

theorem executes_iff : Executes bytes host events ↔
    ∃ n, (run bytes host n).toOption = some ⟨events, .normal⟩ := by
  constructor
  · intro h
    obtain ⟨n, enough⟩ := h.replay
    exact ⟨n, enough 0⟩
  · rintro ⟨n, done⟩
    exact run_sound done

end Leaner.Script
