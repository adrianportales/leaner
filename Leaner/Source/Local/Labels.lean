import Leaner.Source.Local

namespace Leaner.Source.Local.Labels

/-- A different target must keep its name until the correct enclosing
label receives it. The unlabelled switch and loop rules cannot consume it. -/
theorem break_target (env : Env) (name target : String) (k : Kont) :
    step (.unwind env (.breakingTo name) (.labelled target k)) =
      some ([], .unwind env (if name = target then .normal else .breakingTo name) k) := rfl

theorem continue_alias (outer inner : String) (k : Kont) :
    (Kont.labelled inner (.labelled outer k)).loopContinues none (.continuingTo outer) =
      true := by
  change (inner == outer || (outer == outer || k.loopContinues none (.continuingTo outer))) = true
  simp

def breakFinally (pending result : Value) : Stmt :=
  .seq (.label "done" (.block
    (.seq (.tryFinally (.ret (.lit pending)) (.breakTo "done"))
      (.throwValue (.lit .undefined))))) (.ret (.lit result))

/-- A labelled break from finally overrides a pending return. -/
theorem break_finally (pending result : Value) (xs : List Event) :
    Observes (breakFinally pending result) xs ↔ xs = [.returned result] := by
  have obs : Observes (breakFinally pending result) [.returned result] :=
    (observes_iff ..).mpr ⟨20, rfl⟩
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

private def outerLoop : Stmt :=
  .forLoop (.read "left")
    (.label "inner" (.forLoop (.lit (.bool true))
      (.switchDo (.tryFinally (.continueTo "outer") (.assign "seen" (.unary .inc (.read "seen")))))
      (.evaluate (.read "missing"))))
    (.assign "left" (.unary .dec (.read "left")))

/-- Continue crosses the switch, executes finally, bypasses the throwing
inner update and reaches the outer update through a second loop label. -/
def count (n : Nat) : Stmt :=
  .seq (.declare "left" true (.lit (.bigint n)))
    (.seq (.declare "seen" true (.lit (.bigint 0)))
      (.seq (.label "outer" (.label "alias" outerLoop)) (.ret (.read "seen"))))

private def atLoop (left seen : Int) : State :=
  .exec (.bind "left" true (some (.bigint left))
    (.bind "seen" true (some (.bigint seen)) (.scope .empty)))
    outerLoop (.labelled "alias" (.labelled "outer" (.next (.ret (.read "seen")) (.scope .halt))))

private theorem arrive (n : Nat) :
    (start (count n)).map (machine.run 9) = some ([], atLoop n 0) := rfl

private theorem iteration (n : Nat) (seen : Int) :
    machine.run 21 (atLoop (↑(n+1 : Nat)) seen) = ([], atLoop n (seen + 1)) := by
  change (([] : List Event), atLoop (↑(n+1 : Nat) - 1) (seen + 1)) = _
  rw [show (↑(n+1 : Nat) : Int) - 1 = n by omega]

private theorem remaining (n : Nat) (seen : Int) :
    machine.run (21*n + 7) (atLoop n seen) = ([.returned (.bigint (seen + n))], .done) := by
  induction n generalizing seen with
  | zero =>
    rw [show seen + (↑(0 : Nat) : Int) = seen by omega]
    rfl
  | succ n ih =>
    rw [show 21 * (n+1) + 7 = 21 + (21*n + 7) by omega, machine.run_add, iteration]
    simp only [ih, List.nil_append]
    rw [show seen + 1 + (n : Int) = seen + ↑(n+1 : Nat) by omega]

theorem count_exact (n : Nat) (xs : List Event) :
    Observes (count n) xs ↔ xs = [.returned (.bigint n)] := by
  have obs : Observes (count n) [.returned (.bigint n)] := by
    apply (observes_iff ..).mpr
    refine ⟨9 + (21*n + 7), ?_⟩
    have ha := arrive n
    cases hs : start (count n) with
    | none => simp [hs] at ha
    | some i =>
      simp [hs] at ha
      simp [machine.run_add 9, ha, remaining]
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

-- Unreachable jumps, duplicate active names, non-iteration targets and
-- cross-function references all fail before the first transition.
example : start (.branch (.lit (.bool false)) (.breakTo "missing") .skip) = none := by decide
example : start (.label "a" (.block (.label "a" .skip))) = none := by decide
example : start (.label "a" (.block (.whileDo (.lit (.bool true)) (.continueTo "a")))) =
    none := by decide
example : start (.label "a" (.switchDo (.continueTo "a"))) = none := by decide
example : start (.label "a" (.withFunction "f" [] (.breakTo "a") .skip)) = none := by decide
example : step (.unwind .empty (.continuingTo "a")
    (.callReturn .empty "r" (.labelled "a" .halt))) = none := rfl
example : (Stmt.seq (.label "a" .skip) (.label "a" .skip)).valid false = true := by decide
example (name label : String) (k : Kont) :
    (Kont.labelled label k).lookup name = k.lookup name := rfl

-- A matching continue reaches the appropriate test or update for each loop.
example : (start (.seq (.declare "x" true (.lit (.bool true)))
    (.seq (.label "a" (.whileDo (.read "x")
      (.seq (.assign "x" (.lit (.bool false))) (.continueTo "a")))) (.ret (.read "x"))))).map
    (machine.run 30) = some ([.returned (.bool false)], .done) := by decide +kernel
example : (start (.label "a" (.doWhile (.continueTo "a") (.read "missing")))).map
    (machine.run 20) = some ([.threw .referenceError], .done) := by decide +kernel
example : (start (.label "a" (.forLet "i" (.lit .null) (.lit (.bool true))
    (.read "missing") (.continueTo "a")))).map (machine.run 20) =
    some ([.threw .referenceError], .done) := by decide +kernel
example : (start (.label "a" (.whileDo (.lit (.bool true))
    (.label "b" (.switchDo (.breakTo "a")))))).map (machine.run 20) =
    some ([.returned .undefined], .done) := by decide +kernel

end Leaner.Source.Local.Labels
