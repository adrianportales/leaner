import Lemma.Source

/-!
Exact-byte certificates for the existing Boolean and BigInt module grammars.
The target is a function from actual arguments to a local statement tree.
Checking definitional equality to a template ties the proof to the generated
function, including its parameter reads, tags, branch order and lexical names.
The local trace covers the call only. Initialization and export resolution
are specified by the corresponding source protocol.
-/

namespace Lemma.Source.Local.Certified

/-- A strict Boolean call returns the opposite Boolean. Two calls reproduce
the source trace, including the restoration of the original argument. -/
def BooleanCorrect (bytes : List UInt8) (entry : String) (f : List Value → Stmt) : Prop :=
  ∀ b : Bool,
    (∀ xs, Source.Observes bytes entry b xs ↔
      xs = [.initialized, .resolved entry, .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (f [.bool b]) ys ↔ ys = [.returned (.bool (!b))])

def booleanBody (parameter : String) (args : List Value) : Stmt :=
  .seq (.declare parameter true (.lit (args[0]?.getD .undefined)))
    (.ret (.negated (.read parameter)))

theorem boolean {bytes : List UInt8} {entry parameter : String} {f : List Value → Stmt}
    (parsed : check bytes ⟨entry, parameter, parameter⟩ = true)
    (target : f = booleanBody parameter) : BooleanCorrect bytes entry f := by
  subst f
  intro b
  refine ⟨checked_trace parsed b, fun ys => ?_⟩
  have h : Local.Observes (booleanBody parameter [.bool b]) [.returned (.bool (!b))] := by
    apply (observes_iff ..).mpr
    refine ⟨6, ?_⟩
    have params := (of_decide_eq_true parsed).2.1
    rcases params with rfl | rfl <;> cases b <;> rfl
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

/-- An arbitrary pair of mathematical BigInts yields a complete result
or RangeError. All traces, including those containing other events, are
classified for both machines. -/
def BigIntCorrect (bytes : List UInt8) (entry : String) (f : List Value → Stmt) : Prop :=
  ∀ a : BigInt.Args, ∃ result : Except Unit Int,
    (∀ xs, BigInt.ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome result]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent result])

def bigintBody (form : BigInt.Form) (args : List Value) : Stmt :=
  let x := args[0]?.getD .undefined
  let y := args[1]?.getD .undefined
  match form with
  | .compute op =>
    .seq (.declare "a" true (.lit x))
      (.seq (.declare "b" true (.lit y))
        (.ret (term (.binary op .first .second))))
  | .grant =>
    let available := Expr.read "available"
    let requested := Expr.read "requested"
    let zero := Expr.lit (.bigint 0)
    .seq (.declare "available" true (.lit x))
      (.seq (.declare "requested" true (.lit y))
        (.seq (.branch (.orElse (.bin .le available zero) (.bin .le requested zero))
                (.ret zero) .skip)
              (.ret (.choose (.bin .le requested available) requested available))))

private theorem finish (env : Env) (e : Expr) (r : Except Unit Int)
    (eval : e.eval env = match r with
      | .ok x => .ok (.bigint x)
      | .error () => .error .rangeError) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([bigIntEvent r], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok x => .unwind env (.returned x) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge, eval]
  cases r <;> rfl

private theorem compute_run (op : BigInt.Op) (x y : Int) :
    (start (bigintBody (.compute op) [.bigint x, .bigint y])).map (machine.run 9) =
      some ([bigIntEvent (BigInt.applyOp op x y)], .done) := by
  let env : Env := Env.bind "a" true (some (.bigint x))
    (.bind "b" true (some (.bigint y)) (.scope .empty))
  change some (machine.run 3 (.exec env (.ret (term (.binary op .first .second)))
      (.scope .halt))) = _
  apply congrArg some
  apply finish
  cases op <;> rfl

private theorem le_eval (env : Env) (l r : Expr) (x y : Int)
    (hl : l.eval env = .ok (.bigint x)) (hr : r.eval env = .ok (.bigint y)) :
    (Expr.bin .le l r).eval env = .ok (.bool (decide (x ≤ y))) := by
  rw [Expr.eval, hl, hr]
  change Except.ok (ε := Fault) (Value.bool (some (decide (y < x)) == some false)) =
    .ok (.bool (decide (x ≤ y)))
  by_cases h : x ≤ y <;> simp [h] <;> omega

private theorem grant_run (x y : Int) :
    (start (bigintBody .grant [.bigint x, .bigint y])).map (machine.run 14) =
      some ([bigIntEvent (BigInt.Form.grant.tree.body.eval ⟨x, y⟩)], .done) := by
  let env : Env := Env.bind "available" true (some (.bigint x))
    (.bind "requested" true (some (.bigint y)) (.scope .empty))
  let l := Expr.read "available"
  let r := Expr.read "requested"
  let zero := Expr.lit (.bigint 0)
  let guard := Expr.orElse (.bin .le l zero) (.bin .le r zero)
  let rest := Stmt.ret (.choose (.bin .le r l) r l)
  let k := Kont.next rest (.scope .halt)
  have edge : machine.step (.exec env (.branch guard (.ret zero) .skip) k) =
      some ([], match guard.eval env with
        | .ok v => enter env (if v.truthy then .ret zero else .skip) k
        | .error f => .unwind env (.thrown f) k) := rfl
  have test : guard.eval env = .ok (.bool (decide (x ≤ 0) || decide (y ≤ 0))) := by
    unfold guard
    rw [Expr.eval, le_eval env l zero x 0 rfl rfl, le_eval env r zero y 0 rfl rfl]
    cases decide (x ≤ 0) <;> rfl
  change some (machine.run 7 (.exec env (.branch guard (.ret zero) .skip) k)) = _
  rw [Machine.run, edge, test, BigInt.grant_policy]
  by_cases hx : x ≤ 0
  · simp only [hx, decide_true, Bool.true_or,
      (show max 0 (min x y) = 0 by omega)]
    rfl
  by_cases hy : y ≤ 0
  · simp only [hy, decide_true, Bool.or_true,
      (show max 0 (min x y) = 0 by omega)]
    rfl
  simp only [hx, hy, decide_false, Bool.or_false, (show max 0 (min x y) = min x y by omega)]
  change some (machine.run 3 (.exec env rest (.scope .halt))) = _
  apply congrArg some
  apply finish
  rw [Expr.eval, le_eval env r l y x rfl rfl]
  by_cases h : y ≤ x
  · simp only [h, decide_true, (show min x y = y by omega)]
    rfl
  · simp only [h, decide_false, (show min x y = x by omega)]
    rfl

theorem bigint {bytes : List UInt8} {entry : String} {form : BigInt.Form} {f : List Value → Stmt}
    (parsed : BigInt.parse bytes = some form) (name : entry = form.tree.name)
    (target : f = bigintBody form) : BigIntCorrect bytes entry f := by
  subst f entry
  intro a
  refine ⟨form.tree.body.eval a, BigInt.checked_trace parsed a, fun ys => ?_⟩
  have h : Local.Observes (bigintBody form [.bigint a.first, .bigint a.second])
      [bigIntEvent (form.tree.body.eval a)] := by
    apply (observes_iff ..).mpr
    cases form with
    | grant => exact ⟨14, grant_run _ _⟩
    | compute op => exact ⟨9, compute_run op _ _⟩
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

/-- Transfer an independently identified form's result to the actual target. -/
theorem BigIntCorrect.exact {bytes : List UInt8} {form : BigInt.Form} {f : List Value → Stmt}
    (h : BigIntCorrect bytes form.tree.name f) (parsed : BigInt.parse bytes = some form)
    (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (form.tree.body.eval a)] := by
  obtain ⟨result, src, tgt⟩ := h a
  have trace := (BigInt.checked_trace parsed a _).mp ((src _).mpr rfl)
  rw [tgt]
  cases result <;> cases ht : form.tree.body.eval a <;>
    simp [ht, BigInt.outcome] at trace <;> simp [trace]

/-- For the exact grant source, the generated branches implement the quota
policy for every pair of integers, including negative balances and requests. -/
theorem BigIntCorrect.grant {bytes : List UInt8} {f : List Value → Stmt}
    (h : BigIntCorrect bytes "grant" f)
    (x y : Int) (ys : List Local.Event) :
    Local.Observes (f [.bigint x, .bigint y]) ys ↔
      ys = [.returned (.bigint (max 0 (min x y)))] := by
  obtain ⟨result, src, _⟩ := h ⟨x, y⟩
  obtain ⟨form, hb, he, _⟩ := (src _).mpr rfl
  have formEq : form = .grant := by
    cases form with
    | grant => rfl
    | compute op => exact absurd he (show "grant" ≠ "compute" by decide)
  subst form
  have t := BigIntCorrect.exact (form := .grant) h
    ((BigInt.parse_iff _ _).mpr hb) ⟨x, y⟩ ys
  rw [BigInt.grant_policy] at t
  exact t

-- A constant zero would satisfy a mere upper bound but fails the exact policy.
example : ¬ BigIntCorrect BigInt.Form.grant.bytes "grant"
    (fun _ => .ret (.lit (.bigint 0))) := by
  intro h
  have actual : Local.Observes (.ret (.lit (.bigint 0))) [.returned (.bigint 0)] :=
    (observes_iff ..).mpr ⟨3, rfl⟩
  exact absurd ((h.grant 1 1 _).mp actual) (by decide)

end Lemma.Source.Local.Certified
