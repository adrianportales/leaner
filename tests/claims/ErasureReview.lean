import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Util.NumObjs
import QuotaPolicy

namespace ErasureClaims
open Lean Leaner.Source Leaner.Check.Erasure

-- Require the reviewed proof paths and make sure the JS proofs do not
-- assume the typed declarations. Report sizes for comparison across runs.
run_cmd do
  let env ← getEnv
  for (name, required) in [
      (``booleanArtifact, [``BooleanProject.negate, ``checkBoolean, ``Local.Certified.boolean]),
      (``grantArtifact, [``GrantProject.grant, ``checkGrant, ``Local.Certified.bigint]),
      (``booleanErasure, [``TypeScript.boolean_trace, ``Leaner.Source.checked_trace]),
      (``grantErasure, [``TypeScript.grant_trace, ``BigInt.grant_trace]),
      (``booleanPolicy, [``booleanArtifact, ``booleanErasure]),
      (``grantPolicy, [``grantArtifact, ``grantErasure, ``Quota.grant]),
      (``allocateExact, [``grantPolicy, ``Quota.allocate, ``demand]),
      (``allocateBounds, [``allocateExact])] do
    let some (.thmInfo thm) := env.checked.get.find? name
      | throwError "Missing theorem {name}"
    let closure := ((CollectAxioms.collect name).run env).run {} |>.2
    for dep in required do
      unless closure.visited.contains dep do throwError "{name} is missing {dep}"
    if name == ``booleanArtifact || name == ``grantArtifact then
      for dep in closure.visited.toList do
        if (`Leaner.Source.TypeScript).isPrefixOf dep then
          throwError "{name} unexpectedly requires {dep}"
    unless closure.axioms.size == 2 && closure.axioms.contains ``propext &&
        closure.axioms.contains ``Quot.sound do
      throwError "Unexpected axioms for {name}"
    IO.println s!"{name}: {← thm.value.numObjs} proof objects, {closure.visited.toList.length} declarations"
end ErasureClaims
