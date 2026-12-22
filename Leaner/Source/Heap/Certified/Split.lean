import Leaner.Source.Heap.Certified.Branches

/-!
Keep a decision symbolic while reducing both continuations in the kernel.
Selecting one path has the same result as ordinary left-to-right source
evaluation. The VM proof uses this representation for its own branches.
The generated certificate bounds the number of paths, independently of
the unbounded integers quantified by the theorem.
-/
namespace Leaner.Source.Heap.Certified.Branches

inductive Tree (α : Type) where
  | leaf (a : α)
  | test (b : Bool) (yes no : Tree α)

namespace Tree
variable {α β : Type}

def run : Tree α → α
  | .leaf a => a
  | .test b yes no => if b then yes.run else no.run

def bind (t : Tree α) (k : α → Tree β) : Tree β :=
  match t with
  | .leaf a => k a
  | .test b yes no => .test b (yes.bind k) (no.bind k)

theorem run_bind (t : Tree α) (k : α → Tree β) :
    (t.bind k).run = (k t.run).run := by
  induction t with
  | leaf => rfl
  | test b _ _ ih it => cases b <;> simp [run, bind, ih, it]

def map (t : Tree α) (f : α → β) : Tree β := t.bind fun a => .leaf (f a)

theorem run_map (t : Tree α) (f : α → β) : (t.map f).run = f t.run := by
  rw [map, run_bind]
  rfl

def holds (p : α → Prop) : Tree α → Prop
  | .leaf a => p a
  | .test b yes no => if b then yes.holds p else no.holds p

theorem holds_of_run (t : Tree α) (p : α → Prop) (h : p t.run) : t.holds p := by
  induction t with
  | leaf => exact h
  | test b _ _ ih it =>
    cases b
    · exact it h
    · exact ih h

end Tree

/-- A separate comparison parameter permits a definitionally matching
representation of the VM's comparison results. Equivalence to the source
operators will be required before selecting a path. -/
abbrev Compare := Comparison → Int → Int → Bool

def Expr.paths (cmp : Compare) (env : Env) : Expr → Tree Reply
  | .literal n => .leaf (.ok (.integer n))
  | .boolean b => .leaf (.ok (.boolean b))
  | .ref name => .leaf ((Expr.ref name).eval env)
  | .unary op a => (a.paths cmp env).bind fun
    | .error f => .leaf (.error f)
    | .ok x => .leaf (op.apply x)
  | .binary (.arithmetic op) a b => (a.paths cmp env).bind fun
    | .error f => .leaf (.error f)
    | .ok (.integer x) => (b.paths cmp env).bind fun
      | .error f => .leaf (.error f)
      | .ok (.integer y) => .leaf (.ok (.integer (op.eval x y)))
      | .ok _ => .leaf (.error .outside)
    | .ok _ => .leaf (.error .outside)
  | .binary (.compare op) a b => (a.paths cmp env).bind fun
    | .error f => .leaf (.error f)
    | .ok (.integer x) => (b.paths cmp env).bind fun
      | .error f => .leaf (.error f)
      | .ok (.integer y) => .leaf (.ok (.boolean (cmp op x y)))
      | .ok _ => .leaf (.error .outside)
    | .ok _ => .leaf (.error .outside)
  | .binary (.logical and) a b => (a.paths cmp env).bind fun
    | .error f => .leaf (.error f)
    | .ok x =>
      let rhs := b.paths cmp env
      let lhs := Tree.leaf (Except.ok (ε := Failure) x)
      if and then .test x.truthy rhs lhs else .test x.truthy lhs rhs
  | .choose test yes no => (test.paths cmp env).bind fun
    | .error f => .leaf (.error f)
    | .ok x => .test x.truthy (yes.paths cmp env) (no.paths cmp env)

theorem Expr.run_paths (env : Env) (e : Expr) :
    (e.paths Comparison.eval env).run = e.eval env := by
  induction e with
  | literal | boolean | ref => rfl
  | unary op a ia =>
    rw [paths, Tree.run_bind, ia, eval]
    cases a.eval env <;> rfl
  | binary op a b ia ib =>
    cases op with
    | arithmetic | compare =>
      rw [paths, Tree.run_bind, ia, eval]
      cases a.eval env with
      | error => rfl
      | ok x =>
        cases x with
        | boolean => rfl
        | integer =>
          simp only [Tree.run_bind, ib]
          cases b.eval env with
          | error => rfl
          | ok y => cases y <;> rfl
    | logical and =>
      rw [paths, Tree.run_bind, ia, eval]
      cases a.eval env with
      | error => rfl
      | ok x =>
        cases and <;> simp only [Bool.false_eq_true, ↓reduceIte, Tree.run, ib]
        all_goals
          change _ = if x.truthy then _ else _
          cases x.truthy <;> rfl
  | choose test yes no ih iy ino =>
    rw [paths, Tree.run_bind, ih, eval]
    cases test.eval env with
    | error => rfl
    | ok x =>
      simp only [Tree.run, iy, ino]
      rfl

def Body.paths (cmp : Compare) (env : Env) : Body → Tree Completion
  | .finish how e => (e.paths cmp env).bind fun
    | .error f => .leaf (.failed f)
    | .ok x => .leaf (.finish how x)
  | .localVar name _ init rest => (init.paths cmp env).bind fun
    | .error f => .leaf (.failed f)
    | .ok x => rest.paths cmp ((name, x) :: env)
  | .branch test yes no _ => (test.paths cmp env).bind fun
    | .error f => .leaf (.failed f)
    | .ok x => .test x.truthy (yes.paths cmp env) (no.paths cmp env)
  | .block inner => inner.paths cmp env

theorem Body.run_paths (env : Env) (b : Body) :
    (b.paths Comparison.eval env).run = b.exec env := by
  induction b generalizing env with
  | finish _ e =>
    rw [paths, Tree.run_bind, Expr.run_paths, exec]
    cases e.eval env <;> rfl
  | localVar _ _ init _ ih =>
    rw [paths, Tree.run_bind, Expr.run_paths, exec]
    cases init.eval env with
    | error => rfl
    | ok => exact ih _
  | branch test yes no _ iy ino =>
    rw [paths, Tree.run_bind, Expr.run_paths, exec]
    cases test.eval env with
    | error => rfl
    | ok => simp only [Tree.run, iy, ino]
  | block _ ih => exact ih _

def Formula.paths (f : Formula) (xs : List Int) : Tree Completion :=
  f.body.paths Comparison.eval (f.env xs)

theorem Formula.run_paths (f : Formula) (xs : List Int) :
    (f.paths xs).run = f.answer xs := Body.run_paths _ _

end Leaner.Source.Heap.Certified.Branches
