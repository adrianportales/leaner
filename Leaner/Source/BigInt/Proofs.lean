import Leaner.Source.BigInt

/-! Structural meaning of every body in the fragment. Prove that the
small-step machine realizes it, independently of any fixed step budget. -/
namespace Leaner.Source.BigInt

def Term.eval (a : Args) : Term → Except Unit Int
  | .first => .ok a.first
  | .second => .ok a.second
  | .lit x => .ok x
  | .binary op l r => do
    let x ← l.eval a
    let y ← r.eval a
    applyOp op x y

def Test.eval (a : Args) : Test → Except Unit Bool
  | .le l r => do
    let x ← l.eval a
    let y ← r.eval a
    return decide (x ≤ y)
  | .either l r => do
    if ← l.eval a then return true else r.eval a

def Body.eval (a : Args) : Body → Except Unit Int
  | .ret v => v.eval a
  | .early g v rest => do
    if ← g.eval a then v.eval a else rest.eval a
  | .choose g y n => do
    if ← g.eval a then y.eval a else n.eval a

private def resume (k : α → State) : Except Unit α → State
  | .ok x => k x
  | .error () => .throwingRangeError

variable {m : Module} {xs : List Event}

private theorem silent {s t : State} (edge : step m s = some ([], t))
    (tail : (machine m).Executes t xs) : (machine m).Executes s xs :=
  .next (events := []) edge tail

private theorem term_steps (a : Args) (e : Term) (k : IntK)
    (h : (machine m).Executes (resume (fun x => .int a x k) (e.eval a)) xs) :
    (machine m).Executes (.term a e k) xs := by
  induction e generalizing k with
  | first | second | lit => exact silent rfl h
  | binary op l r ihl ihr =>
    refine silent rfl (ihl (.left op r k) ?_)
    rw [Term.eval] at h
    cases hl : l.eval a with
    | error => rw [hl] at h; exact h
    | ok x =>
      refine silent rfl (ihr (.right op x k) ?_)
      cases hr : r.eval a with
      | error => rw [hl, hr] at h; exact h
      | ok y =>
        rw [hl, hr] at h
        change (machine m).Executes (resume _ (applyOp op x y)) xs at h
        refine silent ?_ h
        cases ho : applyOp op x y <;> simp [step, ho, resume]

private theorem test_steps (a : Args) (g : Test) (k : BoolK)
    (h : (machine m).Executes (resume (fun x => .bool a x k) (g.eval a)) xs) :
    (machine m).Executes (.test a g k) xs := by
  induction g generalizing k with
  | le l r =>
    refine silent rfl (term_steps a l (.leLeft r k) ?_)
    rw [Test.eval] at h
    cases hl : l.eval a with
    | error => rw [hl] at h; exact h
    | ok x =>
      refine silent rfl (term_steps a r (.leRight x k) ?_)
      cases hr : r.eval a with
      | error => rw [hl, hr] at h; exact h
      | ok y => rw [hl, hr] at h; exact silent rfl h
  | either l r ihl ihr =>
    refine silent rfl (ihl (.either r k) ?_)
    rw [Test.eval] at h
    cases hl : l.eval a with
    | error => rw [hl] at h; exact h
    | ok x =>
      rw [hl] at h
      cases x with
      | true => exact silent rfl h
      | false => exact silent rfl (ihr k h)

private theorem return_steps (a : Args) (v : Term)
    (h : (machine m).Executes (resume .returning (v.eval a)) xs) :
    (machine m).Executes (.term a v .ret) xs := by
  apply term_steps
  cases hv : v.eval a with
  | error => rw [hv] at h; exact h
  | ok => rw [hv] at h; exact silent rfl h

private theorem body_steps (a : Args) (code : Body)
    (h : (machine m).Executes (resume .returning (code.eval a)) xs) :
    (machine m).Executes (.body a code) xs := by
  induction code with
  | ret v => exact silent rfl (return_steps a v h)
  | early g v rest ih =>
    refine silent rfl (test_steps a g (.early v rest) ?_)
    rw [Body.eval] at h
    cases hg : g.eval a with
    | error => rw [hg] at h; exact h
    | ok b =>
      rw [hg] at h
      cases b with
      | true => exact silent rfl (return_steps a v h)
      | false => exact silent rfl (ih h)
  | choose g y n =>
    refine silent rfl (test_steps a g (.choose y n) ?_)
    rw [Body.eval] at h
    cases hg : g.eval a with
    | error => rw [hg] at h; exact h
    | ok b =>
      rw [hg] at h
      cases b with
      | true => exact silent rfl (return_steps a y h)
      | false => exact silent rfl (return_steps a n h)

def outcome : Except Unit Int → Event
  | .ok x => .normal x
  | .error () => .rangeError

theorem complete (m : Module) (a : Args) :
    Observes m a [.initialized, .resolved m.name, outcome (m.body.eval a)] := by
  unfold Observes
  refine silent (t := .evaluate m.name a) rfl ?_
  refine Machine.Executes.next (m := machine m) (s := .evaluate m.name a)
    (events := [.initialized]) (rest := [.resolved m.name, outcome (m.body.eval a)])
    (t := .resolve m.name a) rfl ?_
  refine Machine.Executes.next (m := machine m) (s := .resolve m.name a)
    (events := [.resolved m.name]) (rest := [outcome (m.body.eval a)])
    (t := .call a) (by simp [machine, step]) ?_
  refine silent rfl (body_steps a m.body ?_)
  cases m.body.eval a with
  | ok v =>
    exact .next (m := machine m) (s := .returning v)
      (events := [.normal v]) (rest := []) rfl .done
  | error =>
    exact .next (m := machine m) (s := .throwingRangeError)
      (events := [.rangeError]) (rest := []) rfl .done

theorem trace_iff (m : Module) (a : Args) (trace : List Event) :
    Observes m a trace ↔ trace = [.initialized, .resolved m.name, outcome (m.body.eval a)] :=
  ⟨fun h => Machine.Executes.unique h (complete m a), fun h => h.symm ▸ complete m a⟩

end Leaner.Source.BigInt
