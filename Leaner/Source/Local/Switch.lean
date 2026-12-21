import Leaner.Source.Local

namespace Leaner.Source.Local.Switch

/-- Initializing across synthetic branch scopes changes the visible value
of the selected name and preserves the result of every other lookup. -/
theorem read_initialized {env next : Env} {name : String} {v : Value}
    (h : initReserved env name v = .ok next) (query : String) :
    next.read query = if name = query then .ok v else env.read query := by
  induction env generalizing next with
  | empty => contradiction
  | scope outer ih =>
    cases he : initReserved outer name v <;> simp [initReserved, he, Except.map] at h
    subst next
    simp only [Env.read]
    exact ih he
  | vector key values rest ih =>
    cases he : initReserved rest name v <;> simp [initReserved, he, Except.map] at h
    subst next
    simp only [Env.read]
    exact ih he
  | bind key writable cell rest ih =>
    by_cases hk : key = name
    · simp only [initReserved, if_pos hk] at h
      exact Env.read_update h query
    · cases he : initReserved rest name v <;> simp [initReserved, hk, he, Except.map] at h
      subst next
      by_cases hq : key = query
      · subst query
        simp [Env.read, Ne.symm hk]
      · simp [Env.read, hq, ih he]

/-- Initialization can never be used to overwrite a visible binding,
including an initialized const or a mutable shadow of an outer name. -/
theorem already_initialized {env : Env} {name : String} {old : Value}
    (h : env.read name = .ok old) (v : Value) :
    initReserved env name v = .error .typeError := by
  induction env with
  | empty => contradiction
  | scope outer ih => simp [initReserved, ih h, Except.map]
  | vector key values rest ih => simp [initReserved, ih h, Except.map]
  | bind key writable cell rest ih =>
    by_cases hk : key = name
    · subst key
      cases cell <;> simp [Env.read, initReserved, Env.init, Env.update] at *
    · simp only [Env.read, if_neg hk] at h
      simp [initReserved, hk, ih h, Except.map]

theorem initialize_once {env next : Env} {name : String} {v : Value}
    (h : initReserved env name v = .ok next) (replacement : Value) :
    initReserved next name replacement = .error .typeError :=
  already_initialized (old := v) (by simpa using read_initialized h name) replacement

/-- The switch consumes exactly an unlabelled break. In particular,
continue passes through it to an enclosing iteration. -/
theorem exit (env : Env) (c : Completion) (k : Kont) :
    step (.unwind env c (.switchExit k)) =
      some ([], .unwind env (if c = .breaking then .normal else c) k) := by
  cases c <;> rfl

/-- Two guarded clauses in one switch scope. Reaching the declaration
initializes the value exposed to a later clause by fallthrough. Skipping the
declaration leaves a temporal dead zone even with an outer binding. -/
def sharedBinding (outer inner : Value) (declareHere readHere : Bool) : Stmt :=
  .seq (.declare "x" true (.lit outer))
    (.seq (.switchDo
      (.seq (.reserve "x" false)
        (.seq (.branch (.lit (.bool declareHere)) (.initialize "x" (.lit inner)) .skip)
          (.branch (.lit (.bool readHere)) (.ret (.read "x")) .breakLoop))))
      (.ret (.read "x")))

theorem sharedBinding_exact (outer inner : Value) (declareHere readHere : Bool)
    (xs : List Event) :
    Observes (sharedBinding outer inner declareHere readHere) xs ↔
      xs = [if readHere then
              if declareHere then .returned inner else .threw .referenceError
            else .returned outer] := by
  let result : Event := if readHere then
      if declareHere then .returned inner else .threw .referenceError
    else .returned outer
  have obs : Observes (sharedBinding outer inner declareHere readHere) [result] := by
    apply (observes_iff ..).mpr
    exact ⟨30, by cases declareHere <;> cases readHere <;> rfl⟩
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

-- Early errors include unreachable clauses and duplicate switch bindings.
example : start (.switchDo (.seq (.reserve "x" false) (.reserve "x" true))) =
    none := by decide
example : start (.switchDo (.branch (.lit (.bool false)) .continueLoop .skip)) =
    none := by decide
example : start (.switchDo (.withFunction "f" [] .breakLoop .skip)) = none := by decide

-- Selector expressions see reserved names before the first clause runs.
example : (start (.switchDo (.seq (.branch (.read "x") .skip .breakLoop)
    (.reserve "x" true)))).map (machine.run 20) =
    some ([.threw .referenceError], .done) := by decide +kernel
example : (start (.switchDo (.seq (.reserve "x" false)
    (.seq (.initialize "x" (.lit .undefined)) (.assign "x" (.lit .null)))))).map
    (machine.run 20) = some ([.threw .typeError], .done) := by decide +kernel

-- A break resumes the rest of this loop body, but a continue bypasses
-- that return and reaches the throwing update.
private def nested (action : Stmt) : Stmt :=
  .forLoop (.lit (.bool true))
    (.seq (.switchDo action) (.ret (.lit .null))) (.evaluate (.read "missing"))

example : (start (nested .breakLoop)).map (machine.run 20) =
    some ([.returned .null], .done) := by decide +kernel
example : (start (nested .continueLoop)).map (machine.run 20) =
    some ([.threw .referenceError], .done) := by decide +kernel

end Leaner.Source.Local.Switch
