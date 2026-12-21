import Positive

open Leaner.Source Leaner.Source.Local

namespace Positive

-- Account for a prefix of internal transitions in the complete trace.
private theorem silent {s t : State} {ys : List Event} (n : Nat)
    (steps : machine.run n s = ([], t)) (tail : machine.Executes t ys) :
    machine.Executes s ys := by
  obtain ⟨m, replay⟩ := tail.replay
  apply Machine.run_sound (n := n + (m + 0))
  rw [machine.run_add n, steps]
  exact replay 0

-- The array occupies three slots in the iterator frame. The uninitialized
-- head binding is shadowed by a fresh const on each trip through the body.
private def frame (x y z sum : Int) (i : JS.Number) : Env :=
  let locals : Env :=
    .bind "x" true (some (.bigint x))
      (.bind "y" true (some (.bigint y))
        (.bind "z" true (some (.bigint z))
          (.bind "sum" true (some (.bigint sum)) (.scope .empty))))
  .bind "amount" false none
    (.bind "#0" true (some (.bigint x))
      (.bind "#1" true (some (.bigint y))
        (.bind "#2" true (some (.bigint z))
          (.bind "#3" true (some (.number i)) (.scope locals)))))

private def bodyFrame (x y z sum amount : Int) (i : JS.Number) : Env :=
  .scope (.bind "amount" false (some (.bigint amount)) (.scope (frame x y z sum i)))

private def addAmount : Stmt :=
  .seq (.assign "sum" (.bin .add (.read "sum") (.read "amount")))
    (.evaluate (.read "sum"))

private def test (x y z sum amount : Int) (i : JS.Number) (k : Kont) : State :=
  .exec (bodyFrame x y z sum amount i)
    (.branch (.bin .gt (.read "amount") (.lit (.bigint 0))) addAmount .skip)
    (.scope (.scope k))

-- Rejoin the two paths before advancing the iterator. This case split is
-- independent of which element was selected and of the remaining iterations.
private theorem accumulate (x y z sum amount : Int) (i : JS.Number) {k : Kont}
    {ys : List Event}
    (tail : machine.Executes (.unwind (frame x y z (sum + max 0 amount) i) .normal k) ys) :
    machine.Executes (test x y z sum amount i k) ys := by
  have edge : machine.step (test x y z sum amount i k) =
      some ([], enter (bodyFrame x y z sum amount i)
        (if some (decide (0 < amount)) == some true then addAmount else .skip)
        (.scope (.scope k))) := rfl
  by_cases pos : 0 < amount
  · rw [show max 0 amount = amount by omega] at tail
    refine silent 8 ?_ tail
    rw [Machine.run, edge, decide_eq_true pos]
    rfl
  · rw [show max 0 amount = 0 by omega, Int.add_zero] at tail
    refine silent 5 ?_ tail
    rw [Machine.run, edge, decide_eq_false pos]
    rfl

/-- The generated for-of loop returns exactly the sum of the positive BigInt
arguments. This theorem concerns the generated definition and trusts lowering. -/
theorem total_exact (x y z : Int) (ys : List Event) :
    Local.Observes (Positive.total [.bigint x, .bigint y, .bigint z]) ys ↔
      ys = [.returned (.bigint (max 0 x + max 0 y + max 0 z))] := by
  have obs : Observes (total [.bigint x, .bigint y, .bigint z])
      [.returned (.bigint (max 0 x + max 0 y + max 0 z))] := by
    refine ⟨enter .empty (total [.bigint x, .bigint y, .bigint z]) .halt, rfl, ?_⟩
    -- Setup reaches the first test in 34 transitions. Each subsequent
    -- increment, guard and slot selection takes nine more.
    refine silent 34 rfl ?_
    apply accumulate x y z 0 x (.ofNat 0)
    rw [Int.zero_add]
    refine silent 9 rfl ?_
    apply accumulate x y z (max 0 x) y (.ofNat 1)
    refine silent 9 rfl ?_
    apply accumulate x y z (max 0 x + max 0 y) z (.ofNat 2)
    -- The last increment reaches the exit test and the return.
    exact Machine.run_sound (n := 10) rfl
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

end Positive
