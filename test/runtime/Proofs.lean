import Lemma.Script.Flip

open Lemma.Script
private def program := "console.log(1 + 2 * 3);\n".toUTF8.data.toList

example : (run program .console 10).toOption = some ⟨[], .exhausted⟩ := by decide +kernel
example : Executes program .console [.log (.ofNat 7)] :=
  run_sound (fuel := 11) (by decide +kernel)

example : ¬ Executes program .console [.log (.ofNat 8)] := by
  have h : Executes program .console [.log (.ofNat 7)] :=
    run_sound (fuel := 11) (by decide +kernel)
  rw [h.exact_trace]
  decide +kernel

example : ¬ Executes [255] .console [] := by
  rintro ⟨p, parsed, _⟩
  have : (parse [255]).toOption = none := by decide +kernel
  rw [parsed] at this
  contradiction

example (bytes : List UInt8) (host : Host) (events : List Event)
    (h : Executes bytes host events) :
    ∃ n, ∀ k, (run bytes host (n + k)).toOption = some ⟨events, .normal⟩ :=
  h.replay

example (bytes : List UInt8) (host : Host) (events : List Event) :
    Executes bytes host events ↔
    ∃ n, (run bytes host n).toOption = some ⟨events, .normal⟩ :=
  executes_iff

private def parsed := (parse program).toOption.getD []

example : steps parsed = 11 := by decide +kernel
example : trace parsed = [.log (.ofNat 7)] := by decide +kernel

example (p : Program) (bytes : List UInt8) (events : List Event) (h : parse bytes = .ok p) :
    Executes bytes .console events ↔ events = trace p := parsed_trace h events

example (p : Program) (k : Nat) : evaluate .console (steps p + k) p = ⟨trace p, .normal⟩ :=
  enough_steps p k

-- No hypothesis about the expression shape, nesting or number of calls.
example {bytes : List UInt8} {p : Program} (h : parse bytes = .ok p) :
    steps p ≤ 2 * bytes.length ∧ 2 * bytes.length ≤ defaultFuel :=
  parsed_steps h

example {bytes : List UInt8} {p : Program} (h : parse bytes = .ok p) :
    run bytes .console defaultFuel = .ok ⟨trace p, .normal⟩ :=
  default_run h

example {fuel : Nat} {p : Program} (short : fuel < steps p) :
    (evaluate .console fuel p).completion = .exhausted ∧
      ∃ event rest, trace p = (evaluate .console fuel p).events ++ event :: rest :=
  insufficient_steps short

example {fuel : Nat} {p : Program} {events : List Event} :
    evaluate .console fuel p = ⟨events, .normal⟩ ↔
      steps p ≤ fuel ∧ events = trace p :=
  normal_iff

-- Tie the theorem's true case to the bytes used by the standalone CLI test.
private def flipFixture := include_str "../../examples/runtime/flip.js"

example : flipFixture.toUTF8.data.toList = Functions.flipBytes true := by decide +kernel
