import Lean.Elab.Command
import Lean.Util.CollectAxioms
import JavaScriptProofs

/-! The Rust tests regenerate each example from its exact source bytes.
Here we check the transitive axioms of the resulting declarations and
require each statement to refer to the corresponding export or source trace relation. -/

open Lean

run_cmd do
  let env ← getEnv
  let checks := [
    (`Same.same_correct, `Same.same),
    (`Strict.strict_correct, `Strict.strict),
    (`JavaScriptProofs.comparisons_differ, `Same.same),
    (`Revenue.revenue_correct, `Revenue.revenue),
    (`JavaScriptProofs.revenue, `Revenue.revenue),
    (`Access.allowed_correct, `Access.allowed),
    (`JavaScriptProofs.allowed, `Access.allowed),
    (`Negate.negate_correct, `Negate.negate),
    (`Grant.grant_correct, `Grant.grant),
    (`FormulaExample.compute42_correct, `FormulaExample.compute42),
    (`Pricing.total_correct, `Pricing.total),
    (`Budget.affordable_correct, `Budget.affordable),
    (`JavaScriptProofs.affordable, `Budget.affordable),
    (`JavaScriptProofs.affordable_source, `Leaner.Source.Local.Named.PredicateTrace),
    (`Safe.quotient_correct, `Safe.quotient),
    (`JavaScriptProofs.negate, `Negate.negate),
    (`JavaScriptProofs.grant, `Grant.grant),
    (`JavaScriptProofs.total, `Pricing.total),
    (`JavaScriptProofs.quotient, `Safe.quotient),
    (`JavaScriptProofs.zero_divisor, `FormulaExample.compute42),
    (`JavaScriptProofs.formula, `FormulaExample.compute42),
    (`Positive.total_exact, `Positive.total),
    (`JavaScriptProofs.factorial, `Factorial.fact)]
  for (name, decl) in checks do
    let some (.thmInfo t) := env.checked.get.find? name
      | throwError "Missing JavaScript proof {name}"
    unless t.type.getUsedConstants.contains decl do
      throwError "{name} does not mention {decl}"
    let closure := ((CollectAxioms.collect name).run env).run {} |>.2
    for ax in closure.axioms do
      unless [`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "{name} relies on {ax}"
    IO.println s!"{name} uses {closure.axioms}"
