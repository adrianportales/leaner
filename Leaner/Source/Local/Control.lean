import Leaner.Source.Local

namespace Leaner.Source.Local.Control

/-- A normally completed finally restores the saved completion. Every
abrupt exit replaces it. Both paths keep writes made during cleanup. -/
theorem finally_exit (env : Env) (k : Kont) (pending result : Completion) :
    step (.unwind env result (.resume pending k)) =
      some ([], .unwind env (if result = .normal then pending else result) k) := by
  cases result <;> rfl

private theorem replay_exact {s : Stmt} {xs ys : List Event} (n : Nat)
    (h : (start s).map (machine.run n) = some (xs, .done)) :
    Observes s ys ↔ ys = xs := by
  have obs : Observes s xs := (observes_iff ..).mpr ⟨n, h⟩
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

theorem catch_primitive (v replacement : Value) (xs : List Event) :
    Observes (.tryCatch (.throwValue (.lit v)) (.ret (.lit replacement))) xs ↔
      xs = [.returned replacement] := replay_exact 8 rfl

theorem finally_throws (v replacement : Value) (xs : List Event) :
    Observes (.tryFinally (.ret (.lit v)) (.throwValue (.lit replacement))) xs ↔
      xs = [.threwValue replacement] := replay_exact 9 rfl

theorem finally_normal (v ignored : Value) (xs : List Event) :
    Observes (.tryFinally (.ret (.lit v)) (.evaluate (.lit ignored))) xs ↔
      xs = [.returned v] := replay_exact 9 rfl

private def loopBody : Stmt :=
  .forLoop (.read "left")
    (.tryFinally .continueLoop (.assign "seen" (.unary .inc (.read "seen"))))
    (.assign "left" (.unary .dec (.read "left")))

/-- Count each entry into finally while continuing past the loop body.
The loop update runs after restoring continue, before the next guard. -/
def countCleanups (n : Nat) : Stmt :=
  .seq (.declare "left" true (.lit (.bigint n)))
    (.seq (.declare "seen" true (.lit (.bigint 0)))
      (.seq loopBody (.ret (.read "seen"))))

private def atLoop (left seen : Int) : State :=
  .exec (.bind "left" true (some (.bigint left))
    (.bind "seen" true (some (.bigint seen)) (.scope .empty)))
    loopBody (.next (.ret (.read "seen")) (.scope .halt))

private theorem arrive (n : Nat) :
    (start (countCleanups n)).map (machine.run 7) = some ([], atLoop n 0) := rfl

private theorem iteration (n : Nat) (seen : Int) :
    machine.run 13 (atLoop (↑(n+1 : Nat)) seen) = ([], atLoop n (seen + 1)) := by
  change (([] : List Event), atLoop (↑(n+1 : Nat) - 1) (seen + 1)) = _
  rw [show (↑(n+1 : Nat) : Int) - 1 = n by omega]

private theorem remaining (n : Nat) (seen : Int) :
    machine.run (13*n + 5) (atLoop n seen) = ([.returned (.bigint (seen + n))], .done) := by
  induction n generalizing seen with
  | zero =>
    rw [show seen + (↑(0 : Nat) : Int) = seen by omega]
    rfl
  | succ n ih =>
    rw [show 13 * (n+1) + 5 = 13 + (13*n + 5) by omega, machine.run_add, iteration]
    simp only [ih, List.nil_append]
    rw [show seen + 1 + (n : Int) = seen + ↑(n+1 : Nat) by omega]

theorem countCleanups_exact (n : Nat) (xs : List Event) :
    Observes (countCleanups n) xs ↔ xs = [.returned (.bigint n)] := by
  apply replay_exact (7 + (13*n + 5))
  have ha := arrive n
  cases hs : start (countCleanups n) with
  | none => simp [hs] at ha
  | some i =>
    simp [hs] at ha
    simp [machine.run_add 7, ha, remaining]

-- Unreachable catch and finally clauses still receive early-error checks.
example : start (.tryCatch .skip .breakLoop) = none := by decide
example : start (.tryFinally (.ret (.lit .undefined)) .continueLoop) = none := by decide
example : start (.forLoop (.lit (.bool false)) .skip .breakLoop) = none := by decide

-- Continue reaches the update, break skips it, and a throw in the guard
-- finishes before the body or update can throw a different exception.
example : (start (.forLoop (.lit (.bool true)) .continueLoop (.evaluate (.read "missing")))).map
    (machine.run 20) = some ([.threw .referenceError], .done) := by decide +kernel
example : (start (.forLoop (.lit (.bool true)) .breakLoop (.evaluate (.read "missing")))).map
    (machine.run 20) = some ([.returned .undefined], .done) := by decide +kernel
example : (start (.forLoop (.read "missing") (.throwValue (.lit .null)) .skip)).map
    (machine.run 20) = some ([.threw .referenceError], .done) := by decide +kernel

-- An error from the handler bypasses that same handler. The finalizer
-- still runs, with a fresh scope, and can replace the pending completion.
example : (start (.tryFinally
    (.tryCatch (.evaluate (.read "missing")) (.throwValue (.lit .null)))
    (.ret (.lit (.bool true))))).map (machine.run 20) =
    some ([.returned (.bool true)], .done) := by decide +kernel
example : (start (.tryCatch (.throwValue (.read "missing"))
    (.throwValue (.lit .undefined)))).map (machine.run 20) =
    some ([.threwValue .undefined], .done) := by decide +kernel

-- The handler sees the surviving write to the outer x. Shadowing in the
-- failed block ends before catch, and cleanup cannot alter a saved value.
example : (start (.seq (.declare "x" true (.lit (.bigint 0)))
    (.tryFinally
      (.tryCatch
        (.seq (.assign "x" (.lit (.bigint 1)))
          (.block (.seq (.declare "x" false (.lit (.bigint 2))) (.throwValue (.read "x")))))
        (.ret (.read "x")))
      (.assign "x" (.lit (.bigint 3)))))).map (machine.run 40) =
    some ([.returned (.bigint 1)], .done) := by decide +kernel

-- A primitive thrown in a for-let body skips the pending assignment.
example : (start (.forLet "i" (.lit (.bigint 0)) (.lit (.bool true)) (.read "missing")
    (.throwValue (.read "i")))).map (machine.run 20) =
    some ([.threwValue (.bigint 0)], .done) := by decide +kernel

end Leaner.Source.Local.Control
