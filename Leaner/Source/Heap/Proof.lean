import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.AuxLemma
import Lean.Meta.Tactic.Cleanup
import Lean.Meta.Tactic.Revert
import Lean.Util.CollectLevelParams
import Leaner.Source.Heap

/-!
For symbolic inputs, it is often enough to reduce control flow and
leave arithmetic expressions unchanged. The helper below proposes
`Eq.refl` under the local binders. The Lean kernel checks the complete
equality before the goal can be closed. No native execution, external
solver, or reduction axiom is used.
-/
namespace Leaner.Source.Heap
open Lean Meta Elab Tactic

elab "heap_refl" : tactic => do
  liftMetaTactic1 fun goal => do
    let goal ← goal.cleanup
    let (_, goal) ← goal.revert (clearAuxDeclsInsteadOfRevert := true) (← goal.getDecl).lctx.getFVarIds
    let type ← instantiateMVars (← goal.getType)
    let proof ← forallTelescope type fun xs target => do
      let some (_, _, rhs) := target.eq? | throwError "heap_refl expects an equality"
      mkLambdaFVars xs (← mkEqRefl rhs)
    let levels := (collectLevelParams {} type).params.toList
    let lemmaName ← withOptions (Elab.async.set · false) do
      mkAuxLemma levels type proof
    goal.assign (mkConst lemmaName (levels.map Level.param))
    return none

end Leaner.Source.Heap
