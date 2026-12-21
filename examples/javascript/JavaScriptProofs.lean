import Factorial
import PositiveProof
import Leaner.Source.Local.Calls
import Grant
import Negate
import FormulaExample
import Pricing
import Safe
import Budget
import Access
import Revenue
import Same
import Strict
import SafeInteger
import SafeDivide
import Product
import Invoice
import Addition
import Difference
import NumberProofs
import Iterative
import Triangle
import Coalesce
import DefaultIfNull
import Guarded
import Summation
import ChainedDivision

/-! Properties of the actual compiled functions. The certificates in the
imports also classify source traces for the exact-byte examples. -/
open Leaner.Source

namespace JavaScriptProofs

theorem sum (xs : List Int) (ys : List Local.Event) :
    Local.Observes (Summation.sum (xs.map Value.bigint)) ys ↔
      ys = [.returned (.bigint xs.sum)] :=
  Summation.sum_correct.sum xs ys

set_option maxRecDepth 4096 in
theorem sum_source (xs : List Int) :
    Local.Fold.ByteTrace
      "export function sum(...values) {\n    let total = 0n;\n    for (const value of values) {\n        total += value;\n    }\n    return total;\n}\n".toUTF8.data.toList
      "sum" (xs.map Value.bigint)
      [.initialized, .resolved "sum", Local.Fold.outcome (.ok (.bigint xs.sum))] :=
  (Summation.sum_correct.call _ _).mpr ((sum xs _).mpr rfl)

theorem sum_terminates (args : List Value) :
    (Local.start (Summation.sum args)).map (Local.machine.run (37 + 15 * args.length)) =
      some ([Local.Fold.event (Local.Fold.eval .add 0 args)], .done) :=
  Summation.sum_correct.replay args

theorem sum_number_first (x : JS.Number) (rest : List Value) (ys : List Local.Event) :
    Local.Observes (Summation.sum (.number x :: rest)) ys ↔ ys = [.threw .typeError] :=
  Summation.sum_correct.short_circuit (args := [.number x]) rfl rest ys

theorem sum_string (xs : List Int) (s : List UInt16) (rest : List Value)
    (ys : List Local.Event) :
    Local.Observes (Summation.sum (xs.map Value.bigint ++ .string s :: rest)) ys ↔
      ys = [.returned (.string (((Value.bigint xs.sum).text ++ s) ++ rest.flatMap Value.text))] := by
  simpa using Summation.sum_correct.concat xs s rest ys

theorem divide_by_zero (xs : List Int) :
    Local.Observes (ChainedDivision.divideBy (xs.map Value.bigint)) [.threw .rangeError] ↔
      0 ∈ xs := by
  simp [ChainedDivision.divideBy_correct.rangeError xs]

/-- Both return zero, false and the empty string unchanged. -/
theorem null_default (value fallback : Value) (ys : List Local.Event) :
    Local.Observes (Coalesce.coalesce [value, fallback]) ys ↔
      Local.Observes (DefaultIfNull.defaultIfNull [value, fallback]) ys :=
  (Coalesce.coalesce_correct.coalesce value fallback ys).trans
    (DefaultIfNull.defaultIfNull_correct.null_default value fallback ys).symm

set_option maxRecDepth 4096 in
theorem coalesce_source (value fallback : Value) :
    Local.Conditional.ByteTrace
      "export function coalesce(value, fallback) {\n    return value ?? fallback;\n}\n".toUTF8.data.toList
      "coalesce" [value, fallback]
      [.initialized, .resolved "coalesce",
        Local.Conditional.outcome (.ok (if value.nullish then fallback else value))] :=
  (Coalesce.coalesce_correct.call _ _).mpr
    ((Coalesce.coalesce_correct.coalesce value fallback _).mpr rfl)

theorem guarded_division (divisor amount : Value) (ys : List Local.Event) :
    Local.Observes (Guarded.guarded [divisor, amount]) ys ↔
      ys = [Local.Conditional.event
        (if divisor.truthy then Local.Arithmetic.applyOp .div amount divisor else .ok divisor)] :=
  Guarded.guarded_correct.guarded_div divisor amount ys

set_option maxRecDepth 4096 in
theorem factorial_source (n : Nat) :
    Local.While.ByteTrace
      "export function factorial(n) {\n    let result = 1n;\n    while (n > 0n) {\n        result *= n;\n        n--;\n    }\n    return result;\n}\n".toUTF8.data.toList
      "factorial" n [.initialized, .resolved "factorial", .normal (Local.Calls.factorial n)] :=
  (Iterative.factorial_correct.call _ _).mpr ((Iterative.factorial_correct.factorial n _).mpr rfl)

theorem iterative_recursive (n : Nat) (ys : List Local.Event) :
    Local.Observes (Iterative.factorial [.bigint n]) ys ↔
      Local.Observes (Factorial.fact [.bigint n]) ys :=
  Iterative.factorial_correct.recursive n ys

theorem iterative_terminates (n : Nat) :
    (Local.start (Iterative.factorial [.bigint n])).map (Local.machine.run (13 + 16*n)) =
      some ([.returned (.bigint (Local.Calls.factorial n))], .done) := by
  simpa [Local.While.Decrement.steps, Local.While.reduce_mul] using
    Iterative.factorial_correct.replay n

theorem triangle (n : Nat) (ys : List Local.Event) :
    Local.Observes (Triangle.triangle [.bigint n]) ys ↔
      ys = [.returned (.bigint (↑(n*(n+1)/2 : Nat) : Int))] :=
  Triangle.triangle_correct.sum n ys

theorem triangle_nonpositive (n : Int) (h : n ≤ 0) (ys : List Local.Event) :
    Local.Observes (Triangle.triangle [.bigint n]) ys ↔ ys = [.returned (.bigint 0)] :=
  Triangle.triangle_correct.nonpositive n h ys

set_option maxRecDepth 4096 in
/-- The caller can pass any list of primitive values, including absent or
surplus arguments. The source relation fixes the exact module bytes. -/
theorem add_source (args : List Value) (r : Except Fault Value) :
    Local.Arithmetic.ByteTrace
      "export function add(left, right) {\n    return left + right;\n}\n".toUTF8.data.toList
      "add" args [.initialized, .resolved "add", Local.Arithmetic.outcome r] ↔
    Local.Observes (Addition.add args) [Local.Arithmetic.event r] :=
  Addition.add_arithmetic_correct.call args r

theorem add_numbers_commute (x y : JS.Number) (ys : List Local.Event) :
    Local.Observes (Addition.add [.number x, .number y]) ys ↔
    Local.Observes (Addition.add [.number y, .number x]) ys := by
  rw [Addition.add_arithmetic_correct.numbers, Addition.add_arithmetic_correct.numbers]
  simp only [Local.Arithmetic.numberOp, JS.Number.add_comm x y]

theorem add_string (s : List UInt16) (v : Value) (ys : List Local.Event) :
    Local.Observes (Addition.add [.string s, v]) ys ↔
      ys = [.returned (.string (s ++ v.text))] :=
  Addition.add_arithmetic_correct.concat_left s v ys

theorem add_mixed (n : JS.Number) (i : Int) (ys : List Local.Event) :
    (Local.Observes (Addition.add [.number n, .bigint i]) ys ↔ ys = [.threw .typeError]) ∧
    (Local.Observes (Addition.add [.bigint i, .number n]) ys ↔ ys = [.threw .typeError]) :=
  Addition.add_arithmetic_correct.mixed n i ys

/-- Compare the two separately generated functions on their shared Number
domain. This lets the checked JS export reuse the existing safe range proof. -/
theorem difference_number (x : JS.Number) (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number x]) ys ↔
      ys = [.returned (.number (Numbers.difference x))] :=
  Difference.difference_correct.difference x ys

theorem difference_safe (x : Int) (hx : JS.Number.Safe x) (hs : JS.Number.Safe (x + 2))
    (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number (.ofInt x)]) ys ↔
      ys = [.returned (.number (.ofInt 2))] := by
  rw [difference_number, Numbers.difference_safe x hx hs]

theorem difference_at_max_safe (ys : List Local.Event) :
    Local.Observes (Difference.difference [.number (.ofInt 9007199254740991)]) ys ↔
      ys = [.returned (.number (.ofInt 1))] := by
  rw [difference_number, Numbers.difference_at_max_safe]

/-- A separately certified export and a private helper have the same
execution when the latter receives the two evaluated arguments. -/
theorem invoice_call (q p : Int) (ys : List Local.Event) :
    Local.Observes (Invoice.invoice [.bigint q, .bigint p]) ys ↔
      Local.Observes (Product.product [.bigint q, .bigint (p+1)]) ys :=
  Invoice.invoice_correct.transfer Product.product_correct
    (a := ⟨q,p⟩) (saved := ⟨q,p+1⟩) rfl rfl ys

theorem invoice (q p : Int) (ys : List Local.Event) :
    Local.Observes (Invoice.invoice [.bigint q, .bigint p]) ys ↔
      ys = [.returned (.bigint (q * (p+1)))] :=
  (invoice_call q p ys).trans ((Product.product_correct.2 ⟨q,p+1⟩).2 ys)

open JS.Number in
/-- The actual function accepts a finite binary64 input exactly when its
magnitude is an integer no larger than 2^53 − 1. -/
theorem safe_integer (sign : Bool) (m : Fin 0x7ff0000000000000) :
    Local.Observes (SafeInteger.safeInteger [.number (.finite sign m)]) [.returned (.bool true)] ↔
      ∃ n : Nat, units m.val = n * scale ∧ n ≤ 9007199254740991 :=
  SafeInteger.safeInteger_correct.safe_integer sign m

/-- These two comparisons disagree exactly on a pair of NaNs or
oppositely signed zeros, for all pairs of modeled primitives. -/
theorem comparisons_differ (a b : Value) :
    (∃ r s, Local.Observes (Same.same [a,b]) [.returned (.bool r)] ∧
      Local.Observes (Strict.strict [a,b]) [.returned (.bool s)] ∧ r ≠ s) ↔
      (a = .number .nan ∧ b = .number .nan) ∨
      (a = .number .zero ∧ b = .number .negZero) ∨
      (a = .number .negZero ∧ b = .number .zero) :=
  Same.same_correct.differ Strict.strict_correct a b

theorem revenue (price count : Int) (ys : List Local.Event) :
    Local.Observes (Revenue.revenue [.bigint price, .bigint count]) ys ↔
      ys = [.returned (.bigint (price * count - 1))] :=
  (Revenue.revenue_correct.2 ⟨price, count⟩).2 ys

theorem allowed (active blocked : Bool) (ys : List Local.Event) :
    Local.Observes (Access.allowed [.bool active, .bool blocked]) ys ↔
      ys = [.returned (.bool (active && !blocked))] :=
  (Access.allowed_correct.2 (active, blocked)).2 ys

theorem negate (b : Bool) (ys : List Local.Event) :
    Local.Observes (Negate.negate [.bool b]) ys ↔
      ys = [.returned (.bool (!b))] :=
  (Negate.negate_correct b).2 ys

theorem grant (balance request : Int) (ys : List Local.Event) :
    Local.Observes (Grant.grant [.bigint balance, .bigint request]) ys ↔
      ys = [.returned (.bigint (max 0 (min balance request)))] :=
  Grant.grant_correct.grant balance request ys

/-- The ordinary precedence parser includes multiplication in the second summand. -/
theorem total (a b : Int) (ys : List Local.Event) :
    Local.Observes (Pricing.total [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (a + b * 2))] :=
  (Pricing.total_correct.2 ⟨a, b⟩).2 ys

set_option maxRecDepth 4096 in
/-- A theorem about a specific byte sequence, including the trailing newline. -/
theorem affordable_source (balance cost : Int) (xs : List Local.Predicate.Event) :
    Local.Named.PredicateTrace
      "export function affordable(balance, cost) {\n    return balance >= cost * 2n;\n}\n".toUTF8.data.toList
      "affordable" ⟨balance, cost⟩ xs ↔
      xs = [.initialized, .resolved "affordable", .completed (.bool (decide (cost * 2 ≤ balance)))] :=
  (Budget.affordable_correct.2 ⟨balance, cost⟩).1 xs

theorem affordable (balance cost : Int) (ys : List Local.Event) :
    Local.Observes (Budget.affordable [.bigint balance, .bigint cost]) ys ↔
      ys = [.returned (.bool (decide (cost * 2 ≤ balance)))] :=
  (Budget.affordable_correct.2 ⟨balance, cost⟩).2 ys

/-- A missing cost also triggers this fault. The value of balance
does not affect the evaluation of the right operand. -/
theorem invalid_cost (args : List Value) (h : ∀ n, args[1]? ≠ some (.bigint n))
    (ys : List Local.Event) :
    Local.Observes (Budget.affordable args) ys ↔ ys = [.threw .typeError] := by
  rw [(Budget.affordable_conditional_correct.2 args).2]
  simp only [Local.Conditional.Tree.eval, Local.Conditional.Op.keep,
    bind, Except.bind, pure, Except.pure, Bool.false_eq_true, if_false]
  cases hx : args[1]? with
  | none => rfl
  | some v =>
    cases v with
    | bigint n => exact False.elim (h n hx)
    | _ => rfl

/-- The zero guard protects the division even when both arguments are zero. -/
theorem quotient (a b : Int) (ys : List Local.Event) :
    Local.Observes (Safe.quotient [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (if b = 0 then 0 else a.tdiv b))] := by
  rw [(Safe.quotient_correct.2 ⟨a, b⟩).2]
  by_cases h : b = 0
  · subst b
    rfl
  · simp [Local.Predicate.Body.eval, Local.Predicate.test, Local.Predicate.Op.apply,
      Local.Predicate.fromInt, BigInt.Term.eval, BigInt.applyOp, Bind.bind, Except.bind,
      Pure.pure, Except.pure, h]
    <;> rfl

theorem guarded_quotient (a b : Int) (ys : List Local.Event) :
    Local.Observes (Guarded.guarded [.bigint b, .bigint a]) ys ↔
      Local.Observes (Safe.quotient [.bigint a, .bigint b]) ys :=
  (Guarded.guarded_correct.guarded_bigints b a ys).trans (quotient a b ys).symm

/-- Rewriting the conditional expression as an early return preserves
the complete observation, including faults, for all BigInt inputs. -/
theorem divide_equivalent (a b : Int) (ys : List Local.Event) :
    Local.Observes (SafeDivide.safeDivide [.bigint a, .bigint b]) ys ↔
      Local.Observes (Safe.quotient [.bigint a, .bigint b]) ys := by
  rw [(SafeDivide.safeDivide_correct.2 ⟨a, b⟩).2, (Safe.quotient_correct.2 ⟨a, b⟩).2]

theorem safe_divide (a b : Int) (ys : List Local.Event) :
    Local.Observes (SafeDivide.safeDivide [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (if b = 0 then 0 else a.tdiv b))] :=
  (divide_equivalent a b ys).trans (quotient a b ys)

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

/-- This proof applies to the generated recursive program. Its source
translation is trusted, unlike the independently parsed examples. -/
theorem factorial (n : Nat) (xs : List Local.Event) :
    Local.Observes (Factorial.fact [.bigint n]) xs ↔
      xs = [.returned (.bigint (Local.Calls.factorial n))] :=
  Local.Calls.factorial_exact n xs

end JavaScriptProofs
