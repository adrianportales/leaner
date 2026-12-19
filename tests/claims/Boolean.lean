/- The test driver supplies the exact fixture as jsBytes and the fresh
   generated Boolean definition. This theorem concerns the narrow source
   model. It does not validate arbitrary compiler output or engine behavior. -/
open Leaner.Source

private def witness : Leaner.Source.Module := ⟨"negate", "value", "value"⟩

private theorem accepted : check jsBytes witness = true := by decide

theorem modeled_calls (b : Bool) (trace : List Event) :
    Observes jsBytes "negate" b trace ↔
      trace = [.initialized, .resolved "negate", .normal (Boolean.negate b),
        .normal (Boolean.negate (Boolean.negate b))] := by
  have exactTrace := checked_trace accepted b trace
  cases b <;> exact exactTrace

-- One step short leaves the second return pending.
example : run witness 14 (.initialize "negate" false) =
    ([.initialized, .resolved "negate", .normal true], .returning false .finish) := by decide

example : run witness 15 (.initialize "negate" true) =
    ([.initialized, .resolved "negate", .normal false, .normal true], .done) := by decide

example : step witness (.resolve "other" true) = none := by decide
example : step witness (.read ⟨"other", true⟩ .finish) = none := by decide
example : check (jsBytes ++ [0]) witness = false := by decide

#print axioms modeled_calls
