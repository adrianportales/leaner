import Leaner.Source.Heap.Certified.Arithmetic
import Leaner.Source.Heap.Certified.Split

/-!
Translation validation for the checked branching grammar. First reconstruct
the whole module and each jump target from the parsed source. Then run the
unchanged VM up to each conditional and retain both continuations. An
equality of these finite trees is a proof obligation for the kernel. The
conclusion concerns unbounded executions of the actual exported function.
-/
namespace Leaner.Source.Heap.Certified.Control
open Branches (Expr Body Formula Completion Scalar Tree)

private def comparison : Branches.Comparison → List Instr
  | .lt => [.binary .lt]
  | .le => [.binary .le]
  | .gt => [.binary .gt]
  | .ge => [.binary .ge]
  | .eq => [.binary .eq]
  | .ne => [.binary .eq, .logicalNot]
  | .strictEq => [.binary .strictEq]
  | .strictNe => [.binary .strictEq, .logicalNot]

private def conditional (pc : Nat) (test : List Instr) (yes no : Nat → List Instr)
    (hasElse : Bool) : List Instr :=
  let next := pc + test.length + 1
  let first := yes next
  let alt := next + first.length + 1
  let second := no alt
  let stop := if hasElse then alt + second.length else alt
  test ++ [.branch .falsy alt] ++ first ++ [.jump stop] ++ second

private def emit : Expr → Nat → List Instr
  | .literal n, _ => [.lit (.bigint n)]
  | .boolean b, _ => [.lit (.bool b)]
  | .ref name, _ => [.read name]
  | .unary op a, pc =>
    let ins := match op with
      | .plus => Instr.unary .plus
      | .minus => .unary .minus
      | .logicalNot => .logicalNot
    emit a pc ++ [ins]
  | .binary op a b, pc =>
    let left := emit a pc
    let next := pc + left.length
    match op with
    | .arithmetic op =>
      let ins := match op with
        | .add => BinOp.add
        | .sub => .sub
        | .mul => .mul
      left ++ emit b next ++ [.binary ins]
    | .compare op => left ++ emit b next ++ comparison op
    | .logical and =>
      let right := emit b (next + 3)
      let test := if and then Test.falsy else Test.truthy
      left ++ [.dup 0, .branch test (next + 3 + right.length), .pop] ++ right
  | .choose test yes no, pc =>
    conditional pc (emit test pc) (emit yes) (emit no) true

/-- Declarations following an early exit guard still occupy cells in
the enclosing scope. A braced arm reserves its own cells on entry. -/
private def reserve : Body → List Instr
  | .localVar name writable _ rest => .reserve name writable :: reserve rest
  | .branch _ _ rest false => reserve rest
  | _ => []

private def code : Body → Nat → List Instr
  | .finish how e, pc =>
    emit e pc ++ [match how with | .normal => Instr.ret | .abrupt => .raise]
  | .localVar name _ init rest, pc =>
    let value := emit init pc
    value ++ [.init name] ++ code rest (pc + value.length + 1)
  | .branch test yes no hasElse, pc =>
    conditional pc (emit test pc) (code yes) (code no) hasElse
  | .block inner, pc =>
    let names := reserve inner
    [.enter] ++ names ++ code inner (pc + names.length + 1) ++ [.leave]

def program (bytes : List UInt8) (f : Formula) : Program :=
  let root : Function := {
    name := "", form := .module, arity := 0
    body := #[.lit .undefined, .reserve f.name true, .init f.name,
      .closure 1, .write f.name, .moduleEnd] }
  let parameters := f.params.map (fun name => Instr.reserve name true)
  let inputs := f.params.zipIdx.flatMap fun (name, i) => [Instr.param i, .init name]
  let start := parameters ++ inputs ++ reserve f.body
  let fn : Function := {
    name := f.name, form := .ordinary, arity := f.params.length
    source := some (0, f.start, f.length)
    body := (start ++ code f.body start.length ++ [Instr.lit .undefined, .ret]).toArray }
  { code := #[root, fn], exports := [(f.name, f.name)], sources := #[Expressions.text bytes] }

/-- The Boolean representation produced by the VM for two BigInts.
Equivalence is established before this representation is used. -/
private def raw : Branches.Compare
  | .lt, x, y => some (decide (x < y)) == some true
  | .le, x, y => some (decide (y < x)) == some false
  | .gt, x, y => some (decide (y < x)) == some true
  | .ge, x, y => some (decide (x < y)) == some false
  | .eq, x, y => decide (x = y)
  | .ne, x, y => !(decide (x = y))
  | .strictEq, x, y => decide (Value.bigint x = Value.bigint y)
  | .strictNe, x, y => !(decide (Value.bigint x = Value.bigint y))

private theorem raw_eq : raw = Branches.Comparison.eval := by
  funext op x y
  apply Bool.eq_iff_iff.mpr
  cases op <;> simp [raw, Branches.Comparison.eval] <;> omega

private def after (c : Context) (pc : Nat) (stack : List Val) : Context :=
  { c with frame := { c.frame with pc, stack } }

/-- One branch step as executed by Instructions.fetch. This proves the
pop, fallthrough and jump destinations and preservation of all other state. -/
private theorem fetch_branch {copy : CopyData} {c : Context} {fn : Function}
    {test : Test} {pc : Nat} {v : Val} {vs : List Val}
    (ok : c.program.code[c.frame.index]? = some fn)
    (ins : fn.body[c.frame.pc]? = some (.branch test pc)) (top : c.frame.stack = v :: vs) :
    Instructions.fetch copy c = .ok (.value .undefined)
      (after c (if test.check v then pc else c.frame.pc + 1) vs) := by
  simp only [Instructions.fetch, frame, functionAt, Heap.program, bind, pure,
    instMonadEval, Progress.bind, ok, ins]
  change ((Instructions.execute copy (.branch test pc) _).bind _) = _
  simp only [Instructions.execute, Instructions.pop, frame, bind, pure, instMonadEval,
    Progress.bind, top, editFrame, modify, modifyGet, instMonadStateOfContextEval]
  cases test.check v <;> rfl

private def fork : State → Option (Bool × State × State)
  | .running c .fetch [] cs =>
    match c.program.code[c.frame.index]? with
    | some fn => match fn.body[c.frame.pc]? with
      | some (.branch test pc) => match c.frame.stack with
        | v :: vs =>
          let next := State.running (after c (c.frame.pc + 1) vs) .fetch [] cs
          let dest := State.running (after c pc vs) .fetch [] cs
          match test with
          | .truthy => some (v.truthy, dest, next)
          | .falsy => some (v.truthy, next, dest)
          | _ => none
        | [] => none
      | _ => none
    | none => none
  | _ => none

private theorem fork_tick {s yes no : State} {b : Bool}
    (h : fork s = some (b, yes, no)) :
    engine.tick s = .advance (if b then yes else no) := by
  unfold fork at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  split at h <;> try contradiction
  rename_i ins
  split at h <;> try contradiction
  rename_i v vs top
  rw [Runtime.tick, fetch_branch ok ins top]
  split at h <;> try contradiction
  all_goals
    cases h
    rcases Bool.eq_false_or_eq_true v.truthy with hv | hv <;>
      simp only [Test.check, hv] <;> rfl

def value : Scalar → Val
  | .integer n => .prim (.bigint n)
  | .boolean b => .bool b

/-- Observable meaning of a source completion. The internal TypeError
slot must be present. A failed premise has no heap interpretation. -/
def post (s : State) : Completion → Prop
  | .finish .normal v => Returns s (value v)
  | .finish .abrupt v => Throws s (value v)
  | .failed .typeError => Arithmetic.ThrowsTypeError s
  | .failed .outside => False

private def project (o : Outcome) : Option Completion :=
  match o.result with
  | .returned (.prim (.bigint i)) => some (.finish .normal (.integer i))
  | .returned (.prim (.bool b)) => some (.finish .normal (.boolean b))
  | .threw (.prim (.bigint i)) => some (.finish .abrupt (.integer i))
  | .threw (.prim (.bool b)) => some (.finish .abrupt (.boolean b))
  | .threw (.obj _) =>
    if o.errorName = some "TypeError" then some (.failed .typeError) else none
  | _ => none

private def realized (s : State) (r : Completion) : Prop :=
  ∃ o, engine.Observes s o ∧ project o = some r

private theorem of_realized {s : State} {r : Completion} (h : realized s r) : post s r := by
  obtain ⟨⟨result, w⟩, ran, output⟩ := h
  simp only [project] at output
  split at output <;> try contradiction
  · cases output; exact ⟨w, ran⟩
  · cases output; exact ⟨w, ran⟩
  · cases output; exact ⟨w, ran⟩
  · cases output; exact ⟨w, ran⟩
  · split at output <;> try contradiction
    cases output
    exact ⟨_, w, ran, by assumption⟩

private theorem realized_iff {s : State} {r : Completion} : realized s r ↔ post s r := by
  refine ⟨of_realized, ?_⟩
  intro h
  cases r with
  | finish how v =>
    cases how <;> cases v <;> obtain ⟨w, ran⟩ := h <;> exact ⟨_, ran, rfl⟩
  | failed why =>
    cases why with
    | outside => exact False.elim h
    | typeError =>
      obtain ⟨id, w, ran, branded⟩ := h
      exact ⟨_, ran, by simp only [project, if_pos branded]⟩

/-- All unrecognized instructions take actual VM steps. Exhaustion,
blocking and unexpected values are distinct from every valid leaf. -/
private def explore : Nat → State → Tree (Option Completion)
  | 0, _ => .leaf none
  | n + 1, s => match fork s with
    | some (b, yes, no) => .test b (explore n yes) (explore n no)
    | none => match engine.tick s with
      | .advance next => explore n next
      | .finish o => .leaf (project o)
      | .stuck => .leaf none

private def result : List Outcome × State → Option Completion
  | ([o], .done) => project o
  | _ => none

private theorem explore_run (n : Nat) (s : State) :
    (explore n s).run = result (engine.run n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [explore, Runtime.run]
    split
    · rename_i b yes no split
      rw [fork_tick split, Tree.run]
      cases b
      · exact ih no
      · exact ih yes
    · cases engine.tick s
      · exact ih _
      · rfl
      · rfl

private theorem unique {s : State} {answer : Completion} {fuel : Nat}
    (done : (explore fuel s).run = some answer) (r : Completion) :
    post s r ↔ r = answer := by
  rw [← realized_iff]
  rw [explore_run] at done
  unfold result at done
  split at done <;> try contradiction
  rename_i o ran
  have observed := Runtime.sound ran
  constructor
  · rintro ⟨other, h, output⟩
    obtain rfl := Runtime.deterministic h observed
    exact Option.some.inj (output.symm.trans done)
  · rintro rfl
    exact ⟨o, observed, done⟩

structure Correct (bytes : List UInt8) (f : Formula) (p : Program) (g : List Value → State) :
    Prop where
  parsed : Branches.parse bytes = some f
  compiled : p = program bytes f
  exported : g = entry p f.name
  source : ∀ xs : List Int, xs.length = f.params.length → ∀ r,
    Branches.Observes bytes f.name xs r ↔ r = f.answer xs
  target : ∀ xs : List Int, xs.length = f.params.length → ∀ r,
    post (g (xs.map Value.bigint)) r ↔ r = f.answer xs

variable {bytes : List UInt8} {f : Formula} {p : Program} {g : List Value → State}

/-- An exact tree match includes every branch test and every final
result. It implies correctness for arbitrary mathematical inputs, even
if tests are correlated or a syntactic path is infeasible. -/
theorem certify {fuel : Nat} (parsed : Branches.parse bytes = some f)
    (compiled : p = program bytes f) (exported : g = entry p f.name)
    (done : ∀ input : Fin f.params.length → Int,
      explore fuel (g ((List.ofFn input).map Value.bigint)) =
        (f.body.paths raw (f.env (List.ofFn input))).map some) : Correct bytes f p g := by
  refine ⟨parsed, compiled, exported, fun _ len => Branches.observes_iff parsed len, ?_⟩
  intro xs len
  rw [← len, raw_eq] at done
  have same : List.ofFn xs.get = xs := by
    apply List.ext_getElem
    · exact List.length_ofFn
    · intro i hi _
      rw [List.getElem_ofFn hi]
      rfl
  specialize done xs.get
  rw [same] at done
  apply unique (fuel := fuel)
  rw [done, Tree.run_map, Branches.Body.run_paths]
  rfl

theorem Correct.agrees (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) (r : Completion) :
    Branches.Observes bytes f.name xs r ↔ post (g (xs.map Value.bigint)) r :=
  (h.source xs size r).trans (h.target xs size r).symm

/-- If all exits share one kind, expose a single return or throw with
a conditional mathematical value. The proposed simplification is checked
against the source tree, independently of the VM certificate. -/
theorem Correct.uniform {α : Type} (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) (how : Exit) (pack : α → Scalar) (t : Tree α)
    (ok : f.paths xs = t.map (fun v => .finish how (pack v))) :
    post (g (xs.map Value.bigint)) (.finish how (pack t.run)) := by
  apply (h.target xs size _).mpr
  rw [← Branches.Formula.run_paths, ok, Tree.run_map]

/-- Different exit kinds yield a conditional proposition, including
branded TypeErrors only where unary plus is actually evaluated. -/
theorem Correct.mixed (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) (t : Tree Completion) (ok : f.paths xs = t) :
    t.holds (post (g (xs.map Value.bigint))) := by
  apply Tree.holds_of_run
  apply (h.target xs size _).mpr
  rw [← ok, Branches.Formula.run_paths]

/-- A short-circuit expression used as a guard can test its retained
operand again. Omit the redundant selection in the displayed result,
while retaining both tests in the source and VM proof trees. -/
theorem retestYes {α : Sort u} {p : Prop} [Decidable p] (a b c : α) :
    (if p then (if p then a else b) else c) = (if p then a else c) := by
  by_cases hp : p <;> simp [hp]

theorem retestNo {α : Sort u} {p : Prop} [Decidable p] (a b c : α) :
    (if p then a else (if p then b else c)) = (if p then a else c) := by
  by_cases hp : p <;> simp [hp]

end Leaner.Source.Heap.Certified.Control
