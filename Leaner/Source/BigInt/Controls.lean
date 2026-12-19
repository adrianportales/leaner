import Leaner.Source.BigInt.Proofs

/-! Controls for expression order and abrupt completion. Every skipped
branch contains a division by zero, so evaluating it would change the trace. -/
namespace Leaner.Source.BigInt

private def fault : Term := .binary .div (.lit 1) (.lit 0)
private def program : Module :=
  ⟨"probe", .early (.either (.le .first (.lit 0)) (.le fault .second))
    (.lit 17) (.ret fault)⟩

private def run (m : Module) (first second : Int) (fuel := 64) :=
  (machine m).run fuel (.initialize m.name ⟨first, second⟩)

example : run program 0 0 =
    ([.initialized, .resolved "probe", .normal 17], .done) := by decide

example : run program 1 0 =
    ([.initialized, .resolved "probe", .rangeError], .done) := by decide

example : run ⟨"choose", .choose (.le .first .second) fault .first⟩ 5 4 =
    ([.initialized, .resolved "choose", .normal 5], .done) := by decide

example : run ⟨"sum", .ret (.binary .add (.binary .mul .first .second)
    (.binary .sub .first .second))⟩ (-5) 3 =
    ([.initialized, .resolved "sum", .normal (-23)], .done) := by decide

-- Stop just before the exceptional completion crosses the call boundary.
private def divide : Module := ⟨"divide", .ret (.binary .div .first .second)⟩

example : run divide 7 0 10 =
    ([.initialized, .resolved "divide"], .throwingRangeError) := by decide
example : (machine divide).run 1 .throwingRangeError = ([.rangeError], .done) := by decide

-- The left subexpression fails before the right operand is entered.
example : run ⟨"left", .ret (.binary .add fault (.lit 42))⟩ 0 0 11 =
    ([.initialized, .resolved "left"], .throwingRangeError) := by decide

example : step divide (.resolve "missing" ⟨1, 0⟩) = none := by decide
example : run divide (-7) 3 =
    ([.initialized, .resolved "divide", .normal (-2)], .done) := by decide
example : run ⟨"mod", .ret (.binary .rem .first .second)⟩ (-7) 3 =
    ([.initialized, .resolved "mod", .normal (-1)], .done) := by decide

end Leaner.Source.BigInt
