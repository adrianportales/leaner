import Grant
import Negate
import FormulaExample

/-! Properties of the actual compiled functions. The certificates in the
imports also classify the source traces for their exact module bytes. -/
open Leaner.Source

namespace JavaScriptProofs

theorem negate (b : Bool) (ys : List Local.Event) :
    Local.Observes (Negate.negate [.bool b]) ys ↔
      ys = [.returned (.bool (!b))] :=
  (Negate.negate_correct b).2 ys

theorem grant (balance request : Int) (ys : List Local.Event) :
    Local.Observes (Grant.grant [.bigint balance, .bigint request]) ys ↔
      ys = [.returned (.bigint (max 0 (min balance request)))] :=
  Grant.grant_correct.grant balance request ys

/-- A branch-free calculation can still throw on a valid BigInt argument. -/
theorem zero_divisor (a : Int) (ys : List Local.Event) :
    Local.Observes (FormulaExample.compute42 [.bigint a, .bigint 1]) ys ↔
      ys = [.threw .rangeError] :=
  (FormulaExample.compute42_correct.2 ⟨a, 1⟩).2 ys

theorem formula (a b : Int) (nonzero : b ≠ 1) (ys : List Local.Event) :
    Local.Observes (FormulaExample.compute42 [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint ((a + b * 2).tdiv (b - 1)))] := by
  rw [(FormulaExample.compute42_correct.2 ⟨a, b⟩).2]
  have h : b - 1 ≠ 0 := by omega
  simp [BigInt.Term.eval, BigInt.applyOp, Bind.bind, Except.bind,
    Pure.pure, Except.pure, h, Local.bigIntEvent]

end JavaScriptProofs
