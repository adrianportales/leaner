import Lean.Util.NumObjs
import ProjectProof
import BooleanView

/- The stock project emit and the readable view have different origins.
This challenge fixes both exports and the actual JS write independently
of the proposed certificate. It makes no claim about TypeScript erasure. -/
namespace ProjectBoolean
set_option maxRecDepth 4096
open Leaner.Source Leaner.Source.Local

def bytes : List UInt8 :=
  "export function negate(x) {\n    return !x;\n}\n//# sourceMappingURL=unary.js.map".toUTF8.data.toList

-- Keep the original one-call contract for arbitrary modeled primitives.
theorem call (v r : Value) :
    MappedUnary.ByteTrace bytes "unary" "negate" v [.initialized, .resolved "negate", .normal r] ↔
    Local.Observes (Generated.negate [v]) [.returned r] :=
  Generated.negate_project_correct.call v r

-- Initialize and resolve once. Feed the actual first return to the second call.
theorem twice (b : Bool) :
    (∀ xs, MappedUnary.TwoCalls bytes "unary" "negate" b xs ↔
      xs = [.initialized, .resolved "negate", .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (Generated.negate [.bool b]) ys ↔
      ys = [.returned (.bool (Boolean.negate b))]) ∧
    (∀ first, Local.Observes (Generated.negate [.bool b]) [.returned first] →
      ∀ zs, Local.Observes (Generated.negate [first]) zs ↔ zs = [.returned (.bool b)]) ∧
    Boolean.negate b = !b ∧ Boolean.negate (Boolean.negate b) = b := by
  obtain ⟨source, first, second⟩ := Generated.negate_project_correct.twice b
  exact ⟨source, first, second, rfl, by cases b <;> rfl⟩

-- Review both the source derivation and the actual imported definitions.
-- Object counts are diagnostics for this Lean build, never pass thresholds.
open Lean in
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``Generated.negate_project_correct, [``Generated.negate, ``MappedUnary.certify, ``Unary.local_trace]),
      (``call, [``Generated.negate_project_correct, ``MappedUnary.Correct.call]),
      (``twice, [``Generated.negate_project_correct, ``Boolean.negate,
        ``MappedUnary.Correct.twice, ``Leaner.Source.two_calls])] do
    let some (.thmInfo thm) := env.checked.get.find? name
      | throwError "Missing theorem {name}"
    let closure := ((CollectAxioms.collect name).run env).run {} |>.2
    for dep in required do
      unless closure.visited.contains dep do throwError "{name} is missing {dep}"
    unless closure.axioms.size == 2 && closure.axioms.contains ``propext &&
        closure.axioms.contains ``Quot.sound do
      throwError "Unexpected axioms for {name}"
    IO.println s!"{name}: {← thm.value.numObjs} proof objects, {closure.visited.toList.length} declarations, {closure.axioms}"
end ProjectBoolean
