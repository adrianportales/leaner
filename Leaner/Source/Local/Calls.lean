import Leaner.Source.Local

namespace Leaner.Source.Local.Calls

/-- An independent factorial specification on naturals. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

private def multiply : Stmt :=
  .ret (.bin .mul (.read "#2") (.read "#1"))

private def args : List Expr := [.read "#0"]

/-- if (n) { return n * fact(n - 1n) } else { return 1n }
Save the left operand, the argument and the result in distinct locals. -/
def factorialBody : Stmt :=
  .branch (.read "n")
    (.seq (.seq (.declare "#2" false (.read "n"))
                (.declare "#0" false (.bin .sub (.read "n") (.lit (.bigint 1)))))
      (.seq (.declare "#1" true (.lit .undefined))
        (.seq (.call "#1" "fact" args) multiply)))
    (.ret (.lit (.bigint 1)))

def factorialProgram (n : Nat) : Stmt :=
  .withFunction "fact" ["n"] factorialBody
    (.seq (.declare "n" true (.lit (.bigint n))) factorialBody)

-- The exported entry declares n directly. Recursive calls enter the body
-- with a fresh frame above the parameter bindings installed by call_enter.
private inductive Origin where
  | entry
  | callee

private def frame (n : Nat) : Origin → Env
  | .entry => .bind "n" true (some (.bigint n)) (.scope (.scope .empty))
  | .callee => .scope (bindParams ["n"] [.bigint n])

private def enterFact (n : Nat) (origin : Origin) (k : Kont) : State :=
  .exec (frame n origin) factorialBody (.scope k)

private def exitFact (n : Nat) (origin : Origin) (k : Kont) : State :=
  .unwind (frame n origin).leave (.returned (.bigint (factorial n))) k

private def caller (n : Nat) (origin : Origin) : Env :=
  .bind "#2" false (some (.bigint n))
    (.bind "#0" false (some (.bigint (↑n - 1)))
      (.bind "#1" true (some .undefined) (.scope (frame n origin))))

private def resume (n : Nat) (origin : Origin) (k : Kont) : Kont :=
  .callReturn (caller n origin) "#1" (.next multiply (.scope (.scope k)))

private theorem before_call (n : Nat) (origin : Origin) (k : Kont) :
    machine.run 11 (enterFact (n+1) origin k) =
      ([], .exec (caller (n+1) origin) (.call "#1" "fact" args)
        (.next multiply (.scope (.scope k)))) := by
  cases origin <;> rfl

private theorem descend (n : Nat) (origin : Origin) (k : Kont)
    (h : k.lookup "fact" = some (["n"], factorialBody)) :
    machine.run 12 (enterFact (n+1) origin k) = ([], enterFact n .callee (resume (n+1) origin k)) := by
  let next := Kont.next multiply (.scope (.scope k))
  have resolved : next.lookup "fact" = some (["n"], factorialBody) := h
  have evaluated : args.mapM (Expr.eval (caller (n+1) origin)) = .ok [.bigint n] := by
    change Except.ok (ε := Fault) [Value.bigint (↑(n+1 : Nat) - 1)] = _
    rw [show (↑(n+1 : Nat) : Int) - 1 = n by omega]
  rw [show 12 = 11 + 1 by rfl, machine.run_add, before_call]
  change machine.run 1 (.exec (caller (n+1) origin) (.call "#1" "fact" args) next) = _
  rw [Machine.run, call_enter "#1" resolved evaluated]
  rfl

private theorem ascend (n : Nat) (origin : Origin) (k : Kont) :
    machine.run 5 (exitFact n .callee (resume (n+1) origin k)) =
      ([], exitFact (n+1) origin k) := by
  unfold exitFact
  rw [show factorial (n+1) = (n+1) * factorial n by rfl, Int.ofNat_mul]
  rfl

private theorem compute (n : Nat) (origin : Origin) (k : Kont)
    (h : k.lookup "fact" = some (["n"], factorialBody)) :
    machine.run (17*n + 4) (enterFact n origin k) = ([], exitFact n origin k) := by
  induction n generalizing k origin with
  | zero => cases origin <;> rfl
  | succ n ih =>
    rw [show 17 * (n+1) + 4 = 12 + ((17*n + 4) + 5) by omega,
        machine.run_add 12, descend n origin k h]
    simp only [machine.run_add (17*n + 4), ih .callee (resume (n+1) origin k) h,
      ascend, List.nil_append]

private def top : Kont := .definition "fact" ["n"] factorialBody (.scope .halt)

/-- A sufficient replay budget in machine transitions. Arithmetic on
arbitrary-size operands is a single primitive operation in this model. -/
theorem factorial_run (n : Nat) :
    (start (factorialProgram n)).map (machine.run (17*n + 11)) =
      some ([.returned (.bigint (factorial n))], .done) := by
  rw [show 17*n + 11 = 4 + ((17*n + 4) + 3) by omega]
  have arrive : (start (factorialProgram n)).map (machine.run 4) =
      some ([], enterFact n .entry top) := rfl
  cases hs : start (factorialProgram n) with
  | none => simp [hs] at arrive
  | some i =>
    simp [hs] at arrive
    simp only [Option.map, machine.run_add 4, arrive, List.nil_append,
      machine.run_add (17*n + 4), compute n .entry top rfl]
    rfl

/-- Every natural BigInt input terminates and returns the specified exact
product. The result quantifies over complete traces, with no fixed fuel cap. -/
theorem factorial_exact (n : Nat) (xs : List Event) :
    Observes (factorialProgram n) xs ↔ xs = [.returned (.bigint (factorial n))] := by
  have obs : Observes (factorialProgram n) [.returned (.bigint (factorial n))] :=
    (observes_iff ..).mpr ⟨_, factorial_run n⟩
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

-- The static check rejects escaping loop control even if the definition
-- appears inside a loop. Forged states also cannot break a caller's loop.
example : start (.whileDo (.lit (.bool false))
    (.withFunction "f" [] .continueLoop .skip)) = none := by decide
example : step (.unwind .empty .breaking
    (.callReturn .empty "r" (.iteration (.lit (.bool true)) .skip none .halt))) = none := rfl
example : start (.withFunction "f" ["x", "x"] .skip .skip) = none := by decide
example : start (.withFunction "f" ["x"] (.declare "x" true (.lit .null)) .skip) =
    none := by decide

private def invoke (params : List String) (body : Stmt) (values : List Expr) : Stmt :=
  .withFunction "f" params body
    (.seq (.declare "r" true (.lit .null))
      (.seq (.call "r" "f" values) (.ret (.read "r"))))

private def run (s : Stmt) := (start s).map (machine.run 160)

-- Missing arguments start as undefined. Parameters are writable even on
-- those calls, and fallthrough overwrites the destination with undefined.
example : run (invoke ["x"] (.ret (.read "x")) []) =
    some ([.returned .undefined], .done) := by decide +kernel
example : run (invoke ["x"] (.seq (.assign "x" (.lit (.bigint 2))) (.ret (.read "x"))) []) =
    some ([.returned (.bigint 2)], .done) := by decide +kernel
example : run (invoke [] .skip []) = some ([.returned .undefined], .done) := by decide +kernel

-- No dynamic capture. Arguments still run in the caller's environment.
example : run (invoke [] (.ret (.read "r")) []) =
    some ([.threw .referenceError], .done) := by decide +kernel
example : run (invoke ["x"] (.ret (.read "x")) [.read "r"]) =
    some ([.returned .null], .done) := by decide +kernel

-- The first abrupt argument wins, even among excess arguments. The
-- callee's throw is never reached in either case.
private def typeError : Expr := .unary .plus (.lit (.bigint 1))
example : run (invoke [] (.throwValue (.lit .null)) [.read "missing", typeError]) =
    some ([.threw .referenceError], .done) := by decide +kernel
example : run (invoke [] (.throwValue (.lit .null)) [typeError, .read "missing"]) =
    some ([.threw .typeError], .done) := by decide +kernel

-- Exceptions restore the caller's frame without writing the destination.
private def recover (body : Stmt) : Stmt :=
  .withFunction "f" ["r"] body
    (.seq (.declare "r" true (.lit (.bigint 7)))
      (.tryCatch (.call "r" "f" [.lit .null]) (.ret (.read "r"))))

example : run (recover (.throwValue (.read "r"))) =
    some ([.returned (.bigint 7)], .done) := by decide +kernel
example : run (recover (.evaluate typeError)) =
    some ([.returned (.bigint 7)], .done) := by decide +kernel
example : run (invoke [] (.throwValue (.lit .null)) []) =
    some ([.threwValue .null], .done) := by decide +kernel

-- Forward references work through calls in both directions.
private def parityBody (other : String) (zero : Bool) : Stmt :=
  .branch (.read "n")
    (.seq (.declare "tmp" true (.lit .undefined))
      (.seq (.call "tmp" other [.unary .dec (.read "n")]) (.ret (.read "tmp"))))
    (.ret (.lit (.bool zero)))

example : run (.withFunction "even" ["n"] (parityBody "odd" true)
    (.withFunction "odd" ["n"] (parityBody "even" false)
      (.seq (.declare "r" true (.lit .undefined))
        (.seq (.call "r" "even" [.lit (.bigint 3)]) (.ret (.read "r")))))) =
    some ([.returned (.bool false)], .done) := by decide +kernel

-- The machine can pause in a recursive call without publishing a result.
example : (start (factorialProgram 6)).map (fun i => (machine.run 30 i).1) =
    some [] := by decide +kernel
example : run (factorialProgram 6) = some ([.returned (.bigint 720)], .done) := by decide +kernel

end Leaner.Source.Local.Calls
