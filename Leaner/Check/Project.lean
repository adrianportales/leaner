import Leaner.Source.Local.MappedUnary
import Lean.Elab.Command
import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

/-! Audit the kernel declaration against the requested JavaScript write.
The producer supplies bytes and names separately from the proposed proof.
Reconstruct the parameter and operation with the Lean grammar. -/
namespace Leaner.Check

open Lean Leaner.Source.Local

deriving instance ToExpr for Unary.Op

-- Check the direct dependencies of the proposed proof. The kernel decision
-- tactic emits an auxiliary theorem for the parse equality.
private def approvedProof (env : Environment) (t : TheoremVal) : Bool := Id.run do
  unless t.value.isAppOfArity ``MappedUnary.certify 8 do return false
  let args := t.value.getAppArgs
  unless args.extract 0 6 == t.type.getAppArgs && args[7]!.isAppOf ``rfl do return false
  let some aux := args[6]!.constName? | return false
  let some (.thmInfo p) := env.checked.get.find? aux | return false
  return aux.getPrefix == t.name && p.value.isAppOf ``of_decide_eq_true

def auditUnary (bytes : List UInt8) (stem entry : String) (target name : Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.checked.get.find? name
    | throwError "Missing project theorem"
  let some (exported, param, op) := MappedUnary.parse bytes stem
    | throwError "Invalid project theorem bytes"
  let expected := mkApp6 (mkConst ``MappedUnary.Correct) (toExpr bytes)
    (toExpr entry) (toExpr stem) (toExpr param) (toExpr op) (mkConst target)
  -- Lean inserts let bindings in long list literals. Eliminate those without
  -- unfolding the predicate or confusing definitionally equal exports.
  let actual ← Elab.Command.liftTermElabM (Meta.zetaReduce t.type)
  unless exported == entry && t.levelParams.isEmpty && actual == expected do
    throwError "Unexpected project theorem subject"
  let closure := ((CollectAxioms.collect name).run env).run {} |>.2
  unless closure.axioms.size == 2 && closure.axioms.contains ``propext &&
      closure.axioms.contains ``Quot.sound do
    throwError "Unexpected project theorem axioms"
  unless approvedProof env t do
    throwError "Unexpected project theorem proof"
  IO.println s!"Checked {name}"

end Leaner.Check
