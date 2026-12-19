import Leaner.Source.Local

namespace Leaner.Source.Local

/-- let i = n; while (i) { i = i - 1n; } return i; -/
def countdown (n : Nat) : Stmt :=
  .seq (.declare "i" true (.lit (.bigint n)))
    (.seq (.whileDo (.read "i") (.assign "i" (.bin .sub (.read "i") (.lit (.bigint 1)))))
      (.ret (.read "i")))

private def atGuard (n : Int) : State :=
  .guard (.bind "i" true (some (.bigint n)) (.scope .empty))
    (.read "i") (.assign "i" (.bin .sub (.read "i") (.lit (.bigint 1))))
    none (.next (.ret (.read "i")) (.scope .halt))

private theorem arrive (n : Nat) :
    (start (countdown n)).map (machine.run 5) = some ([], atGuard n) := by rfl

private theorem iteration (n : Nat) :
    machine.run 4 (atGuard (↑(n+1 : Nat))) = ([], atGuard n) := by
  change (([] : List Event), atGuard (↑(n+1 : Nat) - 1)) = _
  rw [show (↑(n+1 : Nat) : Int) - 1 = n by omega]

private theorem remaining (n : Nat) :
    machine.run (4*n + 5) (atGuard n) = ([.returned (.bigint 0)], .done) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) + 5 = 4 + (4*n + 5) by omega, machine.run_add, iteration]
    simp [ih]

/-- Every natural starting count terminates, with no arbitrary fuel cap. -/
theorem countdown_exact (n : Nat) (xs : List Event) :
    Observes (countdown n) xs ↔ xs = [.returned (.bigint 0)] := by
  have h : Observes (countdown n) [.returned (.bigint 0)] := by
    apply (observes_iff ..).mpr
    refine ⟨5 + (4*n + 5), ?_⟩
    have ha := arrive n
    cases hs : start (countdown n) with
    | none => simp [hs] at ha
    | some i =>
      simp [hs] at ha
      simp [machine.run_add 5, ha, remaining]
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

private def spinning : State :=
  .guard (.scope .empty) (.lit (.bool true)) .skip none (.scope .halt)

private theorem unfinished (n : Nat) : (machine.run n spinning).2 ≠ .done := by
  match n with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    have cycle : machine.run 4 spinning = ([], spinning) := by rfl
    rw [Nat.add_comm, machine.run_add, cycle]
    exact unfinished k

/-- An actual cycle rules out every finite completion. A single timeout
would establish only a prefix of this result. -/
theorem spin_no_completion (xs : List Event) :
    ¬ Observes (.whileDo (.lit (.bool true)) .skip) xs := by
  rw [observes_iff]
  rintro ⟨n, h⟩
  cases n with
  | zero =>
    change some (([] : List Event), State.exec _ _ _) = some (xs, State.done) at h
    cases h
  | succ n =>
    change some ([] ++ (machine.run n spinning).1, (machine.run n spinning).2) =
      some (xs, State.done) at h
    exact unfinished n (congrArg Prod.snd (Option.some.inj h))

-- Early errors apply even to statements that execution would skip.
example : start (.branch (.lit (.bool false))
    (.seq (.declare "x" true (.lit .undefined)) (.declare "x" false (.lit .undefined)))
    .skip) = none := by decide
example : start .breakLoop = none := by decide
example : start (.seq (.ret (.lit .undefined)) .continueLoop) = none := by decide

-- Exhausting the step budget preserves the pending return for resumption.
example : (start (countdown 3)).map (machine.run 21) =
    some ([], .unwind .empty (.returned (.bigint 0)) .halt) := by decide
example : (start (countdown 3)).map (fun s => machine.run 1 (machine.run 21 s).2) =
    some ([.returned (.bigint 0)], .done) := by decide

end Leaner.Source.Local
