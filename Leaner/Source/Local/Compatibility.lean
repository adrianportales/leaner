import Leaner.Source.Local
import Leaner.Source.BigInt.Proofs

/-! Interpret the older, typed function bodies in the shared local language.
Module initialization, export resolution and the number of calls remain the
responsibility of the existing module protocols. -/
namespace Leaner.Source.Local

def negate (b : Bool) : Stmt :=
  .seq (.declare "x" true (.lit (.bool b))) (.ret (.negated (.read "x")))

theorem negate_exact (b : Bool) (xs : List Event) :
    Observes (negate b) xs ↔ xs = [.returned (.bool (!b))] := by
  have h : Observes (negate b) [.returned (.bool (!b))] :=
    (observes_iff ..).mpr ⟨6, by cases b <;> rfl⟩
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

open BigInt in
private def operator : Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

def term : BigInt.Term → Expr
  | .first => .read "a"
  | .second => .read "b"
  | .lit x => .lit (.bigint x)
  | .binary op l r => .bin (operator op) (term l) (term r)

def test : BigInt.Test → Expr
  | .le l r => .bin .le (term l) (term r)
  | .either l r => .orElse (test l) (test r)

def body : BigInt.Body → Expr
  | .ret v => term v
  | .early g v rest => .choose (test g) (term v) (body rest)
  | .choose g y n => .choose (test g) (term y) (term n)

def bigIntBody (a : BigInt.Args) (b : BigInt.Body) : Stmt :=
  .seq (.declare "a" false (.lit (.bigint a.first)))
    (.seq (.declare "b" false (.lit (.bigint a.second))) (.ret (body b)))

private def params (a : BigInt.Args) : Env :=
  .bind "a" false (some (.bigint a.first))
    (.bind "b" false (some (.bigint a.second)) (.scope .empty))

private def tag (f : α → Value) : Except Unit α → Except Fault Value
  | .ok x => .ok (f x)
  | .error () => .error .rangeError

private theorem evalTerm (a : BigInt.Args) (t : BigInt.Term) :
    (term t).eval (params a) = tag .bigint (t.eval a) := by
  induction t with
  | first | second | lit => rfl
  | binary op l r hl hr =>
    rw [term, Expr.eval, hl, hr, BigInt.Term.eval]
    cases l.eval a with
    | error => rfl
    | ok x =>
      cases r.eval a with
      | error => rfl
      | ok y =>
        change binary (operator op) (.bigint x) (.bigint y) = tag .bigint (BigInt.applyOp op x y)
        have h (op : BigInt.Op) :
            binary (operator op) (.bigint x) (.bigint y) =
              (match BigInt.applyOp op x y with
               | .ok z => .ok (.bigint z)
               | .error () => .error .rangeError) := by cases op <;> rfl
        rw [h]
        cases BigInt.applyOp op x y <;> rfl

private theorem evalTest (a : BigInt.Args) (g : BigInt.Test) :
    (test g).eval (params a) = tag .bool (g.eval a) := by
  induction g with
  | le l r =>
    rw [test, Expr.eval, evalTerm, evalTerm, BigInt.Test.eval]
    cases l.eval a with
    | error => rfl
    | ok x =>
      cases r.eval a with
      | error => rfl
      | ok y =>
        change Except.ok (ε := Fault) (Value.bool (some (decide (y < x)) == some false)) =
          .ok (.bool (decide (x ≤ y)))
        by_cases h : x ≤ y <;> simp [h] <;> omega
  | either l r hl hr =>
    rw [test, Expr.eval, hl, hr, BigInt.Test.eval]
    cases l.eval a with
    | error => rfl
    | ok b => cases b <;> rfl

private theorem evalBody (a : BigInt.Args) (b : BigInt.Body) :
    (body b).eval (params a) = tag .bigint (b.eval a) := by
  induction b with
  | ret v => exact evalTerm a v
  | early g v rest ih =>
    rw [body, Expr.eval, evalTest, evalTerm, ih, BigInt.Body.eval]
    cases g.eval a with
    | error => rfl
    | ok b => cases b <;> rfl
  | choose g y n =>
    rw [body, Expr.eval, evalTest, evalTerm, evalTerm, BigInt.Body.eval]
    cases g.eval a with
    | error => rfl
    | ok b => cases b <;> rfl

def bigIntEvent : Except Unit Int → Event
  | .ok x => .returned (.bigint x)
  | .error () => .threw .rangeError

private theorem finish (env : Env) (e : Expr) (v : Except Unit Int)
    (h : e.eval env = tag .bigint v) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([bigIntEvent v], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok x => .unwind env (.returned x) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := by rfl
  rw [Machine.run, edge, h]
  cases v <;> rfl

theorem bigIntBody_exact (a : BigInt.Args) (b : BigInt.Body) (xs : List Event) :
    Observes (bigIntBody a b) xs ↔ xs = [bigIntEvent (b.eval a)] := by
  have h : Observes (bigIntBody a b) [bigIntEvent (b.eval a)] := by
    apply (observes_iff ..).mpr
    refine ⟨9, ?_⟩
    have init : (start (bigIntBody a b)).map (machine.run 6) =
        some ([], .exec (params a) (.ret (body b)) (.scope .halt)) := by rfl
    cases hs : start (bigIntBody a b) with
    | none => simp [hs] at init
    | some s =>
      simp [hs] at init
      change some (machine.run (6 + 3) s) = _
      rw [machine.run_add, init]
      simp [finish _ _ _ (evalBody a b)]
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

end Leaner.Source.Local
