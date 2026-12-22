import Lean.Elab.Command
import Lean.Util.CollectAxioms
import JavaScriptProofs
import ReferenceProofs
import TransferProofs
import CertifiedUpdate
import CertifiedClosure
import CertifiedDivision
import CertifiedNegate
import PixelProofs
import Leaner.Source.Local.MappedUnary

/-! The Rust tests regenerate each example from its exact source bytes.
Here we check the transitive axioms of the resulting declarations and
require each statement to refer to the corresponding export or source trace relation. -/

open Lean

run_cmd do
  let env ← getEnv
  let checks := [
    (`Leaner.Source.Local.MappedUnary.parse_iff, `Leaner.Source.Local.MappedUnary.Mapped),
    (`Leaner.Source.Local.MappedUnary.certify, `Leaner.Source.Local.MappedUnary.Correct),
    (`Leaner.Source.Local.MappedUnary.Correct.grammar, `Leaner.Source.Local.Unary.Parses),
    (`Leaner.Source.Local.MappedUnary.Correct.call, `Leaner.Source.Local.MappedUnary.ByteTrace),
    (`Leaner.Source.Local.MappedUnary.Correct.twice, `Leaner.Source.Local.MappedUnary.TwoCalls),
    (`ReferenceProofs.twice, `References.twice),
    (`ReferenceProofs.twice_no_throw, `References.twice),
    (`ReferenceProofs.read_after_throw, `References.readAfterThrow),
    (`ReferenceProofs.replace_return, `References.replaceReturn),
    (`TransferProofs.conserves_total, `Transfer.totalAfterTransfer),
    (`TransferProofs.same_account, `Transfer.selfTransfer),
    (`TransferProofs.partial_write, `Transfer.failedTransfer),
    (`TransferProofs.no_rollback, `Transfer.failedTransfer),
    (`TransferProofs.brand_guard, `Transfer.checkedTransfer),
    (`CertifiedUpdate.update_correct, `CertifiedUpdate.update),
    (`CertifiedUpdate.update_result, `CertifiedUpdate.update),
    (`CertifiedPixel.pixelOffset_correct, `CertifiedPixel.pixelOffset),
    (`CertifiedPixel.pixelOffset_result, `CertifiedPixel.pixelOffset),
    (`PixelProofs.inBounds, `CertifiedPixel.pixelOffset),
    (`CertifiedClosure.twice_correct, `CertifiedClosure.twice),
    (`CertifiedClosure.twice_result, `CertifiedClosure.twice),
    (`CertifiedDivision.compute_correct, `CertifiedDivision.compute),
    (`CertifiedDivision.compute_result, `CertifiedDivision.compute),
    (`CertifiedDivision.compute_zero, `CertifiedDivision.compute),
    (`CertifiedNegate.negate_correct, `CertifiedNegate.negate),
    (`CertifiedNegate.negate_result, `CertifiedNegate.negate),
    (`Summation.sum_correct, `Summation.sum),
    (`ChainedDivision.divideBy_correct, `ChainedDivision.divideBy),
    (`JavaScriptProofs.sum_source, `Leaner.Source.Local.Fold.ByteTrace),
    (`JavaScriptProofs.sum, `Summation.sum),
    (`JavaScriptProofs.sum_terminates, `Summation.sum),
    (`JavaScriptProofs.sum_number_first, `Summation.sum),
    (`JavaScriptProofs.sum_string, `Summation.sum),
    (`JavaScriptProofs.divide_by_zero, `ChainedDivision.divideBy),
    (`Access.allowed_conditional_correct, `Access.allowed),
    (`Budget.affordable_conditional_correct, `Budget.affordable),
    (`Safe.quotient_conditional_correct, `Safe.quotient),
    (`Coalesce.coalesce_correct, `Coalesce.coalesce),
    (`DefaultIfNull.defaultIfNull_correct, `DefaultIfNull.defaultIfNull),
    (`Guarded.guarded_correct, `Guarded.guarded),
    (`JavaScriptProofs.null_default, `Coalesce.coalesce),
    (`JavaScriptProofs.coalesce_source, `Leaner.Source.Local.Conditional.ByteTrace),
    (`JavaScriptProofs.guarded_division, `Guarded.guarded),
    (`JavaScriptProofs.guarded_quotient, `Guarded.guarded),
    (`JavaScriptProofs.invalid_cost, `Budget.affordable),
    (`Iterative.factorial_correct, `Iterative.factorial),
    (`Triangle.triangle_correct, `Triangle.triangle),
    (`JavaScriptProofs.factorial_source, `Leaner.Source.Local.While.ByteTrace),
    (`JavaScriptProofs.iterative_recursive, `Iterative.factorial),
    (`JavaScriptProofs.iterative_terminates, `Iterative.factorial),
    (`JavaScriptProofs.triangle, `Triangle.triangle),
    (`JavaScriptProofs.triangle_nonpositive, `Triangle.triangle),
    (`Addition.add_correct, `Addition.add),
    (`Addition.add_arithmetic_correct, `Addition.add),
    (`Difference.difference_correct, `Difference.difference),
    (`Product.product_arithmetic_correct, `Product.product),
    (`Pricing.total_arithmetic_correct, `Pricing.total),
    (`JavaScriptProofs.add_source, `Addition.add),
    (`JavaScriptProofs.add_numbers_commute, `Addition.add),
    (`JavaScriptProofs.add_string, `Addition.add),
    (`JavaScriptProofs.add_mixed, `Addition.add),
    (`JavaScriptProofs.difference_number, `Difference.difference),
    (`JavaScriptProofs.difference_safe, `Difference.difference),
    (`JavaScriptProofs.difference_at_max_safe, `Difference.difference),
    (`Product.product_correct, `Product.product),
    (`Invoice.invoice_correct, `Invoice.invoice),
    (`JavaScriptProofs.invoice_call, `Invoice.invoice),
    (`JavaScriptProofs.invoice, `Invoice.invoice),
    (`SafeDivide.safeDivide_correct, `SafeDivide.safeDivide),
    (`JavaScriptProofs.divide_equivalent, `SafeDivide.safeDivide),
    (`JavaScriptProofs.safe_divide, `SafeDivide.safeDivide),
    (`SafeInteger.safeInteger_correct, `SafeInteger.safeInteger),
    (`JavaScriptProofs.safe_integer, `SafeInteger.safeInteger),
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

/- Expected application properties are written independently of the
generated witnesses. A weaker statement that mentions the right constants
can pass the dependency check above but cannot inhabit these types. -/
open Leaner.Source

example (a b : Int) :
    Heap.Returns (CertifiedUpdate.update [.bigint a, .bigint b]) (.prim (.bigint (a + b))) :=
  CertifiedUpdate.update_result a b

example (n : Int) :
    Heap.Returns (CertifiedClosure.twice [.bigint n]) (.prim (.bigint (n + 2))) :=
  CertifiedClosure.twice_result n

example (row col width : Int) :
    Heap.Returns (CertifiedPixel.pixelOffset [.bigint row, .bigint col, .bigint width])
      (.prim (.bigint (4 * (row * width + col)))) :=
  CertifiedPixel.pixelOffset_result row col width

example (a b : Int) (h : b ≠ 0) :
    Heap.Returns (CertifiedDivision.compute [.bigint a, .bigint b]) (.prim (.bigint (a.tdiv b))) :=
  CertifiedDivision.compute_result a b h

example (a : Int) :
    Heap.Certified.ThrowsRangeError (CertifiedDivision.compute [.bigint a, .bigint 0]) :=
  CertifiedDivision.compute_zero a

example (b : Bool) :
    Heap.Returns (CertifiedNegate.negate [.bool b]) (.bool (!b)) :=
  CertifiedNegate.negate_result b

example (n : Int) : Heap.Returns (References.twice [.bigint n]) (.prim (.bigint (n + 2))) :=
  ReferenceProofs.twice n

example (n : Int) (v : Heap.Val) : ¬ Heap.Throws (References.twice [.bigint n]) v :=
  ReferenceProofs.twice_no_throw n v

example (n : Int) :
    Heap.Returns (References.readAfterThrow [.bigint n]) (.prim (.bigint (n + 1))) :=
  ReferenceProofs.read_after_throw n

example (n : Int) : Heap.Throws (References.replaceReturn [.bigint n]) (.prim (.bigint n)) :=
  ReferenceProofs.replace_return n

example (xs : List Int) (ys : List Local.Event) :
    Local.Observes (Summation.sum (xs.map Value.bigint)) ys ↔
      ys = [.returned (.bigint xs.sum)] := JavaScriptProofs.sum xs ys

example (xs : List Int) :
    Local.Observes (ChainedDivision.divideBy (xs.map Value.bigint)) [.threw .rangeError] ↔
      0 ∈ xs := JavaScriptProofs.divide_by_zero xs

example (balance : Value) (cost : JS.Number) (ys : List Local.Event) :
    Local.Observes (Budget.affordable [balance, .number cost]) ys ↔
      ys = [.threw .typeError] :=
  JavaScriptProofs.invalid_cost _ (by simp) ys

example (v fallback : Value) (ys : List Local.Event) :
    Local.Observes (Coalesce.coalesce [v, fallback]) ys ↔
      Local.Observes (DefaultIfNull.defaultIfNull [v, fallback]) ys :=
  JavaScriptProofs.null_default v fallback ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Guarded.guarded [.bigint b, .bigint a]) ys ↔
      ys = [.returned (.bigint (if b = 0 then 0 else a.tdiv b))] :=
  (JavaScriptProofs.guarded_quotient a b ys).trans (JavaScriptProofs.quotient a b ys)

set_option maxRecDepth 4096 in
example (n : Nat) :
    Local.While.ByteTrace
      "export function factorial(n) {\n    let result = 1n;\n    while (n > 0n) {\n        result *= n;\n        n--;\n    }\n    return result;\n}\n".toUTF8.data.toList
      "factorial" n [.initialized, .resolved "factorial", .normal (Local.Calls.factorial n)] :=
  JavaScriptProofs.factorial_source n

example (n : Nat) (ys : List Local.Event) :
    Local.Observes (Iterative.factorial [.bigint n]) ys ↔
      Local.Observes (Factorial.fact [.bigint n]) ys :=
  JavaScriptProofs.iterative_recursive n ys

example (n : Nat) :
    (Local.start (Iterative.factorial [.bigint n])).map (Local.machine.run (13 + 16*n)) =
      some ([.returned (.bigint (Local.Calls.factorial n))], .done) :=
  JavaScriptProofs.iterative_terminates n

example (n : Nat) (ys : List Local.Event) :
    Local.Observes (Triangle.triangle [.bigint n]) ys ↔
      ys = [.returned (.bigint (↑(n*(n+1)/2 : Nat) : Int))] :=
  JavaScriptProofs.triangle n ys

example (n : Int) (h : n ≤ 0) (ys : List Local.Event) :
    Local.Observes (Triangle.triangle [.bigint n]) ys ↔ ys = [.returned (.bigint 0)] :=
  JavaScriptProofs.triangle_nonpositive n h ys

set_option maxRecDepth 4096 in
example (args : List Value) (r : Except Fault Value) :
    Local.Arithmetic.ByteTrace
      "export function add(left, right) {\n    return left + right;\n}\n".toUTF8.data.toList
      "add" args [.initialized, .resolved "add", Local.Arithmetic.outcome r] ↔
    Local.Observes (Addition.add args) [Local.Arithmetic.event r] :=
  JavaScriptProofs.add_source args r

example (x y : JS.Number) (ys : List Local.Event) :
    Local.Observes (Addition.add [.number x, .number y]) ys ↔
    Local.Observes (Addition.add [.number y, .number x]) ys :=
  JavaScriptProofs.add_numbers_commute x y ys

example (s : List UInt16) (v : Value) (ys : List Local.Event) :
    Local.Observes (Addition.add [.string s, v]) ys ↔
      ys = [.returned (.string (s ++ v.text))] := JavaScriptProofs.add_string s v ys

example (n : JS.Number) (i : Int) (ys : List Local.Event) :
    (Local.Observes (Addition.add [.number n, .bigint i]) ys ↔ ys = [.threw .typeError]) ∧
    (Local.Observes (Addition.add [.bigint i, .number n]) ys ↔ ys = [.threw .typeError]) :=
  JavaScriptProofs.add_mixed n i ys

example (n : JS.Number) (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number n]) ys ↔
      ys = [.returned (.number (Numbers.difference n))] :=
  JavaScriptProofs.difference_number n ys

example (x : Int) (hx : JS.Number.Safe x) (hs : JS.Number.Safe (x+2)) (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number (.ofInt x)]) ys ↔
      ys = [.returned (.number (.ofInt 2))] := JavaScriptProofs.difference_safe x hx hs ys

example (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number (.ofInt 9007199254740991)]) ys ↔
      ys = [.returned (.number (.ofInt 1))] := JavaScriptProofs.difference_at_max_safe ys

example (q p : Int) (ys : List Local.Event) :
    Local.Observes (Invoice.invoice [.bigint q, .bigint p]) ys ↔
      Local.Observes (Product.product [.bigint q, .bigint (p+1)]) ys :=
  JavaScriptProofs.invoice_call q p ys

example (q p : Int) (ys : List Local.Event) :
    Local.Observes (Invoice.invoice [.bigint q, .bigint p]) ys ↔
      ys = [.returned (.bigint (q * (p+1)))] := JavaScriptProofs.invoice q p ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (SafeDivide.safeDivide [.bigint a, .bigint b]) ys ↔
      Local.Observes (Safe.quotient [.bigint a, .bigint b]) ys :=
  JavaScriptProofs.divide_equivalent a b ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (SafeDivide.safeDivide [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (if b = 0 then 0 else a.tdiv b))] :=
  JavaScriptProofs.safe_divide a b ys

open JS.Number in
example (sign : Bool) (m : Fin 0x7ff0000000000000) :
    Local.Observes (SafeInteger.safeInteger [.number (.finite sign m)]) [.returned (.bool true)] ↔
      ∃ n : Nat, units m.val = n * scale ∧ n ≤ 9007199254740991 :=
  JavaScriptProofs.safe_integer sign m

example (a b : Value) :
    (∃ r s, Local.Observes (Same.same [a,b]) [.returned (.bool r)] ∧
      Local.Observes (Strict.strict [a,b]) [.returned (.bool s)] ∧ r ≠ s) ↔
      (a = .number .nan ∧ b = .number .nan) ∨
      (a = .number .zero ∧ b = .number .negZero) ∨
      (a = .number .negZero ∧ b = .number .zero) :=
  JavaScriptProofs.comparisons_differ a b

example (a b : Bool) (ys : List Local.Event) :
    Local.Observes (Access.allowed [.bool a, .bool b]) ys ↔
      ys = [.returned (.bool (a && !b))] := JavaScriptProofs.allowed a b ys

example (a : Bool) (ys : List Local.Event) :
    Local.Observes (Negate.negate [.bool a]) ys ↔
      ys = [.returned (.bool (!a))] := JavaScriptProofs.negate a ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Grant.grant [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (max 0 (min a b)))] := JavaScriptProofs.grant a b ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Revenue.revenue [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (a * b - 1))] := JavaScriptProofs.revenue a b ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Pricing.total [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (a + b * 2))] := JavaScriptProofs.total a b ys

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Budget.affordable [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bool (decide (b * 2 ≤ a)))] := JavaScriptProofs.affordable a b ys

set_option maxRecDepth 4096 in
example (a b : Int) (xs : List Local.Predicate.Event) :
    Local.Named.PredicateTrace
      "export function affordable(balance, cost) {\n    return balance >= cost * 2n;\n}\n".toUTF8.data.toList
      "affordable" ⟨a, b⟩ xs ↔
      xs = [.initialized, .resolved "affordable", .completed (.bool (decide (b * 2 ≤ a)))] :=
  JavaScriptProofs.affordable_source a b xs

example (a b : Int) (ys : List Local.Event) :
    Local.Observes (Safe.quotient [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (if b = 0 then 0 else a.tdiv b))] :=
  JavaScriptProofs.quotient a b ys

example (a : Int) (ys : List Local.Event) :
    Local.Observes (FormulaExample.compute42 [.bigint a, .bigint 1]) ys ↔
      ys = [.threw .rangeError] := JavaScriptProofs.zero_divisor a ys

example (a b : Int) (h : b ≠ 1) (ys : List Local.Event) :
    Local.Observes (FormulaExample.compute42 [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint ((a + b * 2).tdiv (b - 1)))] :=
  JavaScriptProofs.formula a b h ys

example (a b c : Int) (ys : List Local.Event) :
    Local.Observes (Positive.total [.bigint a, .bigint b, .bigint c]) ys ↔
      ys = [.returned (.bigint (max 0 a + max 0 b + max 0 c))] :=
  Positive.total_exact a b c ys

example (n : Nat) (ys : List Local.Event) :
    Local.Observes (Factorial.fact [.bigint n]) ys ↔
      ys = [.returned (.bigint (Local.Calls.factorial n))] :=
  JavaScriptProofs.factorial n ys

namespace ProjectUnaryChecks
open Leaner.Source.Local.MappedUnary

private def js := "export function negate(x) { return !x; }"
private def mapped := js ++ "\n//# sourceMappingURL=main.js.map"
private def check (s : String) (stem : String := "main") := parse s.toUTF8.data.toList stem

example : check mapped = some ("negate", "x", .neg) := by decide +kernel
example : check mapped "other" = none := by decide +kernel
example : check js = none := by decide +kernel
example : check (mapped ++ "\n") = none := by decide +kernel
example : check (mapped ++ "\nrun()") = none := by decide +kernel
example : check (js ++ "\n//# sourceMappingURL=a\nrun()//.js.map") "a\nrun()//" = none :=
  by decide +kernel
example : check ("import 'extra'; " ++ mapped) = none := by decide +kernel
example : check ("export function negate(x) { return\n!x; }\n//# sourceMappingURL=main.js.map")
    = none := by decide +kernel

end ProjectUnaryChecks
