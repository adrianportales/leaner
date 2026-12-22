import HelloProof
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.NumObjs

namespace Review
open Lean Leaner.Script

-- An independent statement template. Compare kernel expressions before
-- reducing any script evaluation. Even an extra trailing LF matters.
def claim (bytes : List UInt8) : Prop :=
  Executes bytes .console [.log (.ofNat 7)]

run_cmd do
  let env ← getEnv
  let some (.thmInfo thm) := env.checked.get.find? `HelloProof.result
    | throwError "Missing theorem HelloProof.result"
  let some (.defnInfo template) := env.checked.get.find? ``claim
    | throwError "Missing review template"
  let .lam _ _ body _ := template.value | throwError "Unexpected review template"
  let bytes := "console.log(1 + 2 * 3);\n".toUTF8.data.toList
  unless thm.levelParams.isEmpty && thm.type == body.instantiate1 (toExpr bytes) do
    throwError "Unexpected statement of HelloProof.result"
  unless thm.value.isAppOfArity ``run_sound 5 &&
      thm.value.getAppArgs[3]!.isConstOf ``defaultFuel do
    throwError "Unexpected proof of HelloProof.result"
  for (name, required) in [
      (thm.name, [``run_sound, ``evaluate_sound, ``Leaner.Source.Machine.run_sound,
        ``Leaner.Script.parse, ``tokenize, ``Leaner.Script.step, ``defaultFuel,
        ``JS.Number.add, ``JS.Number.mul]),
      (``Executes.exact_trace, [``Leaner.Source.Machine.Executes.unique]),
      (``executes_iff, [``run_sound, ``Executes.replay, ``Leaner.Source.Machine.Executes.replay])] do
    let some (.thmInfo root) := env.checked.get.find? name
      | throwError "Missing theorem {name}"
    let deps := ((CollectAxioms.collect name).run env).run {} |>.2
    for dep in required do
      unless deps.visited.contains dep do throwError "{name} is missing {dep}"
    unless deps.axioms.size == 2 && deps.axioms.contains ``propext &&
        deps.axioms.contains ``Quot.sound do
      throwError "Unexpected axioms for {name}"
    IO.println s!"Checked {name}, {← root.value.numObjs} proof objects, {deps.visited.toList.length} declarations, {deps.axioms}"

end Review
