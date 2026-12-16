import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Data.Json
import Expected
import Proofs
import NumberProofs
import VSCodeProofs

open Lean

def projectModule (mod : Name) : Bool :=
  (`Leaner).isPrefixOf mod ||
    [`Proofs, `Quota, `NumberProofs, `Numbers, `VSCodeProofs, `VSCodeUInt].contains mod

-- Inspect the kernel declaration, including private helpers. Use the very same
-- traversal as #print axioms, retaining its visited set for dependency evidence.
def inspectRoot (env : Environment) (mod : Name) (t : TheoremVal) : MetaM Json := do
  let expected := env.checked.get.find? (`Expected ++ t.name)
  let closure := ((CollectAxioms.collect t.name).run env).run {} |>.2
  let deps := closure.visited.toList.filter fun n =>
    n != t.name && match env.getModuleIdxFor? n with
      | some idx => projectModule env.header.moduleNames[idx]!
      | none => false
  let premises ← Meta.forallTelescope t.type fun xs _ => do
    let mut premises := #[]
    for x in xs do
      let ty ← Meta.inferType x
      if ← Meta.isProp ty then
        premises := premises.push (toString (← Meta.ppExpr ty))
    return premises
  return Json.mkObj [
    ("name", toJson t.name), ("module", toJson mod),
    -- Ignore binder names and annotations. Unfolding definitions here would
    -- allow an unused sibling with a definitionally equal implementation.
    ("matches", toJson (expected.bind (·.value?) == some t.type)),
    ("type", toJson (toString t.type)),
    ("premises", toJson premises), ("axioms", toJson closure.axioms),
    ("dependencies", toJson deps)]

run_cmd do
  let env ← getEnv
  let mut rows := #[]
  -- Enumerate direct public theorem names separately from the request list.
  -- Subnames include Lean-generated injectivity and equation lemmas.
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if projectModule mod then
      for c in data.constants do
        if let .thmInfo t := c then
          if [`Quota, `Numbers, `VSCode, `JS.Number].contains t.name.getPrefix && !t.name.isInternal then
            rows := rows.push (← Elab.Command.liftTermElabM (inspectRoot env mod t))
  IO.println (toJson rows).compress
