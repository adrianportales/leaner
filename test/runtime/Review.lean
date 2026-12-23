import HelloProof
import Lemma.Script.Flip
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.NumObjs

namespace Review
open Lean Lemma.Script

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
      (thm.name, [``run_sound, ``evaluate_sound, ``Lemma.Source.Machine.run_sound,
        ``Lemma.Script.parse, ``tokenize, ``Lemma.Script.step, ``defaultFuel,
        ``JS.Number.add, ``JS.Number.mul]),
      (``Lemma.Script.Expr.steps_eq, [``Lemma.Script.Expr.steps]),
      (``enough_steps, [``program_run, ``Lemma.Script.Expr.run]),
      (``insufficient_steps, [``Lemma.Source.Machine.run_add, ``Lemma.Script.Expr.run]),
      (``normal_iff, [``enough_steps, ``insufficient_steps]),
      (``parsed_trace, [``program_run, ``Executes.exact_trace]),
      (``parsed_steps, [``parse_size, ``tokenize_length, ``tokensNeeded, ``Lemma.Script.Expr.steps]),
      (``default_run, [``parsed_steps, ``enough_steps, ``defaultFuel]),
      (``arithmetic_file, [``default_run, ``runFileBytes, ``parseFile]),
      (``Functions.flip_twice, [``runFileBytes, ``parseFile, ``Functions.step, ``Lemma.Source.Env.read]),
      (``Functions.run_choose, [``Functions.step, ``Lemma.Source.Value.truthy, ``Lemma.Source.Machine.run]),
      (``Functions.run_fallthrough, [``Functions.step, ``Lemma.Source.Machine.run]),
      (``Functions.step_temporal_dead_zone, [``Functions.step, ``Lemma.Source.Env.read_enter]),
      (``Executes.exact_trace, [``Lemma.Source.Machine.Executes.unique]),
      (``executes_iff, [``run_sound, ``Executes.replay, ``Lemma.Source.Machine.Executes.replay])] do
    let some (.thmInfo root) := env.checked.get.find? name
      | throwError "Missing theorem {name}"
    let deps := ((CollectAxioms.collect name).run env).run {} |>.2
    for dep in required do
      unless deps.visited.contains dep do throwError "{name} is missing {dep}"
    let expected := if name == ``enough_steps then #[``propext] else #[``propext, ``Quot.sound]
    unless deps.axioms.size == expected.size && expected.all deps.axioms.contains do
      throwError "Unexpected axioms for {name}"
    IO.println s!"Checked {name}, {← root.value.numObjs} proof objects, {deps.visited.toList.length} declarations, {deps.axioms}"

end Review
