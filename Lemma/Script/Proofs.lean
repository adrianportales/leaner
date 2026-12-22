import Lemma.Script.Eval

/-!
Normal execution of a script includes successful parsing. It has no
fuel parameter. Only the ready state with no statements left can finish
a derivation. The evaluator can also report a throw or a partial trace.
-/
namespace Lemma.Script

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

/-- The mathematical value of an expression, independent of the evaluation
stack. Each operator uses one rounding in the same Number model. -/
def Expr.number : Expr → JS.Number
  | .literal _ n => .ofNat n
  | .group _ e => e.number
  | .binary _ op left right =>
    match op with
    | .add => .add left.number right.number
    | .mul => .mul left.number right.number

def Expr.steps : Expr → Nat
  | .literal .. => 1
  | .group _ e => e.steps + 1
  | .binary _ _ left right => left.steps + (right.steps + 1 + 1) + 1

def Expr.binaryCount : Expr → Nat
  | .literal .. => 0
  | .group _ e => e.binaryCount
  | .binary _ _ l r => l.binaryCount + r.binaryCount + 1

def Expr.groupCount : Expr → Nat
  | .literal .. => 0
  | .group _ e => e.groupCount + 1
  | .binary _ _ l r => l.groupCount + r.groupCount

theorem Expr.steps_eq (e : Expr) :
    e.steps = 4 * e.binaryCount + e.groupCount + 1 := by
  induction e <;> simp only [steps, binaryCount, groupCount] <;> omega

/-- Count the lookup and the emission in addition to expression steps. -/
def steps : Program → Nat
  | [] => 0
  | s :: rest => s.argument.steps + (steps rest + 1) + 1

def trace (p : Program) : List Event := p.map fun s => .log s.argument.number

private theorem silent {s t : State} (edge : step host s = some ([], t)) (n : Nat) :
    (machine host).run (n + 1) s = (machine host).run n t := by
  have hs : (machine host).step s = some ([], t) := edge
  simp only [Source.Machine.run, hs]
  cases (machine host).run n t
  rfl

private theorem followed_by {s t : State} {n : Nat}
    (h : (machine host).run n s = ([], t)) (k : Nat) :
    (machine host).run (n + k) s = (machine host).run k t := by
  simp only [Source.Machine.run_add, h]
  cases (machine host).run k t
  rfl

/-- An expression consumes exactly its scheduled steps, leaving its
value on the same continuation with no console events. -/
theorem Expr.run (e : Expr) (stack : List Frame) (rest : Program) :
    (machine host).run e.steps (.eval e stack rest) =
      ([], .value e.number stack rest) := by
  induction e generalizing stack with
  | literal => rfl
  | group _ e ih =>
    rw [Expr.steps, silent (t := .eval e stack rest) rfl]
    exact ih stack
  | binary _ op left right ihL ihR =>
    rw [Expr.steps, silent (t := .eval left (.right op right :: stack) rest) rfl,
        followed_by (ihL _), silent (t := .eval right (.apply op left.number :: stack) rest) rfl,
        followed_by (ihR _)]
    cases op <;> rfl

theorem program_run (p : Program) :
    (machine .console).run (steps p) (.ready p) = (trace p, .ready []) := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    rw [steps, silent (t := .eval s.argument [] rest) rfl,
        followed_by (s.argument.run [] rest), Source.Machine.run]
    have emit : (machine .console).step (.value s.argument.number [] rest) =
        some ([.log s.argument.number], .ready rest) := rfl
    simp only [emit, ih]
    rfl

theorem enough_steps (p : Program) (k : Nat) :
    evaluate .console (steps p + k) p = ⟨trace p, .normal⟩ := by
  unfold evaluate
  rw [Source.Machine.run_add, program_run]
  cases k <;> simp [Source.Machine.run, machine, step]

theorem parsed_trace {p : Program} (parsed : parse bytes = .ok p) (xs : List Event) :
    Executes bytes .console xs ↔ xs = trace p := by
  have complete : Executes bytes .console (trace p) :=
    ⟨p, parsed, Source.Machine.run_sound (program_run p)⟩
  exact complete.exact_trace xs

private theorem expression_budget (e : Expr) : e.steps + 1 ≤ 2 * e.tokens := by
  induction e <;> simp only [Expr.steps, Expr.tokens] <;> omega

private theorem program_budget (p : Program) : steps p ≤ 2 * tokensNeeded p := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons s rest ih =>
    have arg := expression_budget s.argument
    simp only [steps, tokensNeeded]
    omega

/-- Two steps per source byte suffice for every successfully parsed script. -/
theorem parsed_steps {p : Program} (parsed : parse bytes = .ok p) :
    steps p ≤ 2 * bytes.length ∧ 2 * bytes.length ≤ defaultFuel := by
  obtain ⟨tokens, limit⟩ := parse_size parsed
  exact ⟨Nat.le_trans (program_budget p) (Nat.mul_le_mul_left 2 tokens), Nat.mul_le_mul_left 2 limit⟩

/-- The console model never runs out of the CLI's budget on an accepted script. -/
theorem default_run {p : Program} (parsed : parse bytes = .ok p) :
    run bytes .console defaultFuel = .ok ⟨trace p, .normal⟩ := by
  obtain ⟨cost, limit⟩ := parsed_steps parsed
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_trans cost limit)
  unfold run
  rw [parsed, hk]
  change Except.ok (evaluate .console _ p) = _
  rw [enough_steps]

end Lemma.Script
