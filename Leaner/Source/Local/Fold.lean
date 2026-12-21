import Leaner.Source.Local.Arithmetic
import Leaner.Source.Local.While

/-!
A strict export folds its rest parameter with a for-of loop. The rest
array is fresh, dense, unmodified and never escapes. The source rules
assume the standard array iterator, no observable iterator cleanup and
enough resources for the primitive operations. The input list contains
already evaluated primitive arguments in call order.
-/
namespace Leaner.Source.Local.Fold

structure Program where
  name : String
  params : String
  acc : String
  item : String
  seed : Nat
  op : BigInt.Op
  deriving Repr, DecidableEq

/-- The first opening parenthesis starts the parameter list. Consume
only the permitted whitespace and three consecutive dots there. The
remaining declaration and initializer use the countdown grammar. -/
def header (bytes : List UInt8) : Option ((String × String × String × Nat) × List Char) := do
  let (before, 40 :: xs) := bytes.span (· != 40) | none
  let 46 :: 46 :: 46 :: after :=
    xs.dropWhile (fun b => b == 32 || b == 9 || b == 10 || b == 13) | none
  While.header (before ++ 40 :: after)

private def word (xs : List Char) : String × List Char :=
  let (letters, rest) := (Infix.trim xs).span fun c => c.isAlphanum || c == '_' || c == '$'
  (String.mk letters, rest)

private def reference (name : String) : Nat → List Char → Option (List Char)
  | 0, _ => none
  | n + 1, '(' :: xs => do
    let ')' :: rest ← reference name n (Infix.trim xs) | none
    return Infix.trim rest
  | _ + 1, xs => do
    let (id, rest) := word xs
    guard (id == name)
    return Infix.trim rest

def forHead (params : String) (xs : List Char) : Option (String × List Char) := do
  let (kw, xs) := word xs
  guard (kw == "for")
  let '(' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "const")
  let (item, xs) := word xs
  guard (Infix.validName item)
  let (kw, xs) := word xs
  guard (kw == "of")
  let ')' :: xs ← reference params (xs.length + 1) (Infix.trim xs) | none
  let '{' :: rest := Infix.trim xs | none
  return (item, rest)

/-- Distinct source names ensure that the loop-head binding cannot
shadow the array being iterated or the mutable accumulator. -/
abbrev Fresh (params acc item : String) : Prop :=
  ["#actual", "#rest", "#0", params, acc, item].Nodup

def parse (bytes : List UInt8) : Option Program := do
  let ((name, params, acc, seed), xs) ← header bytes
  let (item, xs) ← forHead params xs
  guard (Fresh params acc item)
  let (op, xs) ← While.accumulate item acc xs
  While.finish acc xs
  return ⟨name, params, acc, item, seed, op⟩

inductive Parses (bytes : List UInt8) : Program → Prop where
  | loop {name params acc item seed op first second third}
      (decl : header bytes = some ((name, params, acc, seed), first))
      (head : forHead params first = some (item, second))
      (fresh : Fresh params acc item)
      (update : While.accumulate item acc second = some (op, third))
      (exit : While.finish acc third = some ()) :
      Parses bytes ⟨name, params, acc, item, seed, op⟩

theorem parse_iff {bytes m} : parse bytes = some m ↔ Parses bytes m := by
  simp only [parse, bind, Option.bind_eq_some]
  constructor
  · rintro ⟨⟨⟨name, params, acc, seed⟩, first⟩, decl, ⟨item, second⟩, head, _, checked,
      ⟨op, third⟩, update, ⟨⟩, exit, h⟩
    cases h
    have fresh : Fresh params acc item := by
      by_cases ok : Fresh params acc item
      · exact ok
      · simp [guard, ok] at checked
    exact .loop decl head fresh update exit
  · intro h
    cases h with
    | loop decl head fresh update exit =>
      exact ⟨_, decl, _, head, (), by simp [guard, fresh], _, update, (), exit, rfl⟩

theorem Parses.unique {bytes m k} (left : Parses bytes m) (right : Parses bytes k) : m = k :=
  Option.some.inj ((parse_iff.mpr left).symm.trans (parse_iff.mpr right))

/-- The count tracks successful assignments. On the first arithmetic
failure the accumulator is unchanged and no later element is requested. -/
inductive Runs (op : BigInt.Op) : Value → List Value → Nat → Except Fault Value → Prop where
  | done (a) : Runs op a [] 0 (.ok a)
  | fail {a x xs f} (fault : Arithmetic.applyOp op a x = .error f) :
      Runs op a (x :: xs) 0 (.error f)
  | step {a x b xs k r} (updated : Arithmetic.applyOp op a x = .ok b)
      (rest : Runs op b xs k r) : Runs op a (x :: xs) (k + 1) r

def eval (op : BigInt.Op) (seed : Nat) (args : List Value) :=
  args.foldlM (Arithmetic.applyOp op) (.bigint seed)

theorem runs (op : BigInt.Op) (a : Value) (xs : List Value) :
    ∃ k, Runs op a xs k (xs.foldlM (Arithmetic.applyOp op) a) := by
  induction xs generalizing a with
  | nil => exact ⟨_, .done a⟩
  | cons x xs ih =>
    rw [List.foldlM_cons]
    cases h : Arithmetic.applyOp op a x with
    | error => exact ⟨_, .fail h⟩
    | ok b =>
      obtain ⟨k, rest⟩ := ih b
      exact ⟨k + 1, .step h rest⟩

theorem Runs.result {op a xs k r} (run : Runs op a xs k r) :
    xs.foldlM (Arithmetic.applyOp op) a = r := by
  induction run with
  | done => rfl
  | fail fault => rw [List.foldlM_cons, fault]; rfl
  | step updated _ ih => rw [List.foldlM_cons, updated]; exact ih

theorem Runs.count {op a xs k r} (run : Runs op a xs k r) :
    match r with
    | .ok _ => k = xs.length
    | .error _ => k < xs.length := by
  induction run with
  | done => rfl
  | fail => simp
  | @step _ _ _ _ _ r _ _ ih => cases r <;> simpa using ih

theorem Runs.unique {op a xs k j r s} (run : Runs op a xs k r) (other : Runs op a xs j s) :
    k = j ∧ r = s := by
  induction run generalizing j s with
  | done => cases other; exact ⟨rfl, rfl⟩
  | fail fault =>
    cases other with
    | fail e => exact ⟨rfl, fault.symm.trans e⟩
    | step update _ => cases fault.symm.trans update
  | step updated rest ih =>
    cases other with
    | fail fault => cases fault.symm.trans updated
    | step update tail =>
      cases updated.symm.trans update
      obtain ⟨rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl⟩

theorem Runs.first_fault {op a seen b x f}
    (ok : List.foldlM (Arithmetic.applyOp op) a seen = .ok b)
    (fail : Arithmetic.applyOp op b x = .error f) (rest : List Value) :
    Runs op a (seen ++ x :: rest) seen.length (.error f) := by
  induction seen generalizing a with
  | nil =>
    change Except.ok a = _ at ok
    cases ok
    exact .fail fail
  | cons y seen ih =>
    rw [List.foldlM_cons] at ok
    cases h : Arithmetic.applyOp op a y with
    | error e => rw [h] at ok; cases ok
    | ok c =>
      rw [h] at ok
      exact .step h (ih ok)

abbrev Event := Arithmetic.Event
abbrev event := Arithmetic.event
abbrev outcome := Arithmetic.outcome

def ByteTrace (bytes : List UInt8) (entry : String) (args : List Value) (xs : List Event) : Prop :=
  ∃ m k r, Parses bytes m ∧ entry = m.name ∧ Runs m.op (.bigint m.seed) args k r ∧
    xs = [.initialized, .resolved entry, outcome r]

theorem byte_trace {bytes m} (p : Parses bytes m) (args : List Value) (xs : List Event) :
    ByteTrace bytes m.name args xs ↔
      xs = [.initialized, .resolved m.name, outcome (eval m.op m.seed args)] := by
  constructor
  · rintro ⟨other, k, r, parsed, _, run, trace⟩
    obtain rfl := parsed.unique p
    rw [trace, eval, run.result]
  · intro trace
    obtain ⟨k, run⟩ := runs m.op (.bigint m.seed) args
    exact ⟨_, _, _, p, rfl, run, trace⟩

private def operator : BigInt.Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

private def test : Expr := .bin .lt (.read "#0") (.arraySize (.stored "#rest"))
private def current : Expr := .arrayIndex (.stored "#rest") (.read "#0")
private def advance : Stmt := .assign "#0" (.unary .inc (.read "#0"))

private def operation (m : Program) : Expr :=
  .bin (operator m.op) (.read m.acc) (.read m.item)

private def update (m : Program) : Stmt :=
  .seq (.assign m.acc (operation m)) (.evaluate (.read m.acc))

private def body (m : Program) : Stmt :=
  .seq (.declare m.item false current) (.block (update m))

private def loop (m : Program) : Stmt := .forLoop test (body m) advance

private def head (m : Program) : Stmt :=
  .seq (.seq (.reserve m.item false) (.evaluate (.read m.params)))
    (.seq (.declare "#0" true (.lit (.bigint 0))) (loop m))

private def rest (m : Program) : Stmt := .seq (.block (head m)) (.ret (.read m.acc))

private def functionBody (m : Program) : Stmt :=
  .block (.seq (.declare m.acc true (.lit (.bigint m.seed))) (rest m))

/-- The target stores both the original arguments and the zero-offset
rest slice. The readable parameter marks initialization. All element
accesses use the private vector and an exact private BigInt index. -/
def target (m : Program) (args : List Value) : Stmt :=
  .seq (.reserve "#actual" false)
    (.seq (.makeArray (.stored "#actual") (.literal args))
      (.seq (.seq (.reserve "#rest" false)
        (.makeArray (.stored "#rest") (.drop (.stored "#actual") 0)))
        (.seq (.declare m.params true (.lit .undefined)) (functionBody m))))

private structure Distinct (m : Program) : Prop where
  actual : "#actual" ≠ m.params
  rest : "#rest" ≠ m.params
  index : "#0" ≠ m.params
  itemParams : m.item ≠ m.params
  accParams : m.acc ≠ m.params
  itemIndex : m.item ≠ "#0"
  itemAcc : m.item ≠ m.acc
  indexAcc : "#0" ≠ m.acc
  itemRest : m.item ≠ "#rest"
  accRest : m.acc ≠ "#rest"

private theorem distinct {bytes m} (p : Parses bytes m) : Distinct m := by
  cases p with
  | loop _ _ hd _ _ =>
    simp [Fresh] at hd
    obtain ⟨⟨actual, _, _⟩, ⟨rest, ra, ri⟩, ⟨index, za, zi⟩, ⟨pa, pi⟩, ai⟩ := hd
    exact ⟨actual, rest, index, Ne.symm pi, Ne.symm pa, Ne.symm zi, Ne.symm ai, za,
      Ne.symm ri, Ne.symm ra⟩

private theorem checked {m : Program} (d : Distinct m) (args : List Value) :
    (target m args).valid false = true := by
  have valid : (head m).valid false = true := by
    change (decide [m.item, "#0"].Nodup && true && true) = true
    simp [d.itemIndex]
  change (decide ["#actual", "#rest", m.params].Nodup && true &&
    (decide ["#rest", m.params].Nodup && true &&
      (decide ["#rest", m.params].Nodup && true && ((head m).valid false && true)))) = true
  simp [d.actual, d.rest, valid]

private def invocation (m : Program) (args : List Value) (param : Option Value) : Env :=
  .vector "#actual" args (.bind "#actual" false none
    (.vector "#rest" args (.bind "#rest" false none
      (.bind m.params true param (.scope .empty)))))

private def outer (m : Program) (args : List Value) (a : Value) : Env :=
  .bind m.acc true (some a) (.scope (invocation m args (some .undefined)))

private def frame (m : Program) (args : List Value) (a : Value) (index : Option Value) : Env :=
  .bind m.item false none (.bind "#0" true index (.scope (outer m args a)))

private def active (m : Program) (args : List Value) (a : Value) (i : Nat) : Env :=
  frame m args a (some (.bigint i))

private def iteration (m : Program) (args : List Value) (a : Value) (i : Nat)
    (cell : Option Value) : Env :=
  .bind m.item false cell (.scope (active m args a i))

private def exit (m : Program) : Kont :=
  .next (.ret (.read m.acc)) (.scope (.scope .halt))

private def atLoop (m : Program) (args : List Value) (a : Value) (i : Nat) : State :=
  .exec (active m args a i) (loop m) (.scope (exit m))

private def again (m : Program) : Kont := .forIteration test (body m) advance (.scope (exit m))

private theorem followed {s t u : State} {n k : Nat} {ys : List Local.Event}
    (first : machine.run n s = ([], t)) (second : machine.run k t = (ys, u)) :
    machine.run (n + k) s = (ys, u) := by
  rw [machine.run_add, first]
  exact second

private theorem initialized {e next : Env} {name : String} {w : Bool} {value : Expr} {v : Value}
    (k : Kont) (eval : value.eval e = .ok v) (init : e.init name v = .ok next) :
    machine.step (.exec e (.declare name w value) k) = some ([], .unwind next .normal k) := by
  have edge : machine.step (.exec e (.declare name w value) k) =
      some ([], match (do e.init name (← value.eval e)) with
        | .ok new => .unwind new .normal k
        | .error f => .unwind e (.thrown f) k) := rfl
  rw [edge, eval]
  simp only [bind, Except.bind, init]

private theorem evaluate {e : Env} {name : String} {v : Value} (k : Kont)
    (read : e.read name = .ok v) :
    machine.step (.exec e (.evaluate (.read name)) k) = some ([], .unwind e .normal k) := by
  have edge : machine.step (.exec e (.evaluate (.read name)) k) =
      some ([], match e.read name with
        | .ok _ => .unwind e .normal k
        | .error f => .unwind e (.thrown f) k) := rfl
  rw [edge, read]

private theorem assigned (e : Env) (name : String) (value : Expr) (k : Kont) :
    machine.step (.exec e (.assign name value) k) =
      some ([], match (do e.write name (← value.eval e)) with
        | .ok new => .unwind new .normal k
        | .error f => .unwind e (.thrown f) k) := rfl

private theorem arrive {m : Program} (d : Distinct m) (args : List Value) :
    (start (target m args)).map (machine.run 30) =
      some ([], atLoop m args (.bigint m.seed) 0) := by
  let a := Value.bigint m.seed
  let call := invocation m args (some .undefined)
  let uninit := Env.bind m.acc true none (.scope call)
  let before := frame m args a none
  have param : (invocation m args none).init m.params .undefined = .ok call := by
    simp [call, invocation, Env.init, Env.update, d.actual, d.rest, Except.map]
  have init : uninit.init m.acc a = .ok (outer m args a) := by
    simp [uninit, call, outer, Env.init, Env.update]
  have read : before.read m.params = .ok .undefined := by
    simp [before, frame, outer, invocation, Env.read, d.itemParams, d.index, d.accParams,
      d.actual, d.rest]
  have index : before.init "#0" (.bigint 0) = .ok (active m args a 0) := by
    simp [before, frame, active, Env.init, Env.update, d.itemIndex, Except.map]
  rw [start, if_pos (checked d args)]
  change some (machine.run 17 (.exec (invocation m args none) (.declare m.params true (.lit .undefined))
    (.next (functionBody m) (.scope .halt)))) = _
  rw [Machine.run, initialized (w := true) (value := .lit .undefined) _ rfl param]
  change some (machine.run 13 (.exec uninit (.declare m.acc true (.lit a))
    (.next (rest m) (.scope (.scope .halt))))) = _
  rw [Machine.run, initialized (w := true) (value := .lit a) _ rfl init]
  let decl := Stmt.declare "#0" true (.lit (.bigint 0))
  change some (machine.run 5 (.exec before (.evaluate (.read m.params))
    (.next (.seq decl (loop m)) (.scope (exit m))))) = _
  rw [Machine.run, evaluate _ read]
  change some (machine.run 2 (.exec before decl (.next (loop m) (.scope (exit m))))) = _
  unfold decl
  rw [Machine.run, initialized (w := true) (value := .lit (.bigint 0)) _ rfl index]
  rfl

private theorem index_read {m : Program} (d : Distinct m) (args a i) :
    (active m args a i).read "#0" = .ok (.bigint i) := by
  simp [active, frame, Env.read, d.itemIndex]

private theorem vector_read {m : Program} (d : Distinct m) (args a i) :
    (active m args a i).getVector "#rest" = .ok args := by
  simp [active, frame, outer, invocation, Env.getVector, d.itemRest, d.accRest]

private theorem eval_test {m : Program} (d : Distinct m) (args a i) :
    test.eval (active m args a i) = .ok (.bool (decide (i < args.length))) := by
  simp only [test, Expr.eval, index_read d, ArrayRef.read, vector_read d]
  change Except.ok (ε := Fault)
    (Value.bool (some (decide ((i : Int) < (args.length : Int))) == some true)) = _
  simp [Int.ofNat_lt]

private theorem loop_step {m : Program} (d : Distinct m) (args a i) :
    machine.step (atLoop m args a i) = some ([], if i < args.length then
      enter (active m args a i) (body m) (again m)
    else .unwind (active m args a i) .normal (.scope (exit m))) := by
  let e := active m args a i
  have edge : machine.step (atLoop m args a i) =
      some ([], match test.eval e with
        | .error f => .unwind e (.thrown f) (.scope (exit m))
        | .ok v => if v.truthy then enter e (body m) (again m)
          else .unwind e .normal (.scope (exit m))) := rfl
  rw [edge, show test.eval e = _ from eval_test d args a i]
  simp [e, Value.truthy]

private theorem finish {m : Program} (d : Distinct m) (args : List Value) (a : Value) :
    machine.run 7 (atLoop m args a args.length) = ([.returned a], .done) := by
  let k := Kont.scope (.scope .halt)
  have ret : machine.step (.exec (outer m args a) (.ret (.read m.acc)) k) =
      some ([], match (outer m args a).read m.acc with
        | .ok v => .unwind (outer m args a) (.returned v) k
        | .error f => .unwind (outer m args a) (.thrown f) k) := rfl
  have read : (outer m args a).read m.acc = .ok a := by simp [outer, Env.read]
  rw [Machine.run, loop_step d, if_neg (Nat.lt_irrefl _)]
  change machine.run 4 (.exec (outer m args a) (.ret (.read m.acc)) k) = _
  rw [Machine.run, ret, read]
  rfl

private theorem element {m : Program} (d : Distinct m) {args : List Value} {i : Nat} {x : Value}
    (item : args[i]? = some x) (a : Value) :
    current.eval (iteration m args a i none) = .ok x := by
  have idx : (iteration m args a i none).read "#0" = .ok (.bigint i) := by
    simp [iteration, Env.read, d.itemIndex, index_read d]
  have vector : (iteration m args a i none).getVector "#rest" = .ok args := by
    simp [iteration, Env.getVector, d.itemRest, vector_read d]
  simp only [current, Expr.eval, idx, ArrayRef.read, vector, bind, Except.bind, pure, Except.pure]
  simp [ArrayRef.item, item]

private def inside (m : Program) (args : List Value) (a : Value) (i : Nat) (x : Value) : Env :=
  .scope (iteration m args a i (some x))

private def cont (m : Program) : Kont :=
  .next (.evaluate (.read m.acc)) (.scope (.scope (again m)))

private def atAssign (m : Program) (args : List Value) (a : Value) (i : Nat) (x : Value) : State :=
  .exec (inside m args a i x) (.assign m.acc (operation m)) (cont m)

private theorem fetch {m : Program} (d : Distinct m) {args : List Value} {i : Nat} {x : Value}
    (pos : i < args.length) (item : args[i]? = some x) (a : Value) :
    machine.run 6 (atLoop m args a i) = ([], atAssign m args a i x) := by
  have init : (iteration m args a i none).init m.item x = .ok (iteration m args a i (some x)) := by
    simp [iteration, Env.init, Env.update]
  rw [Machine.run, loop_step d, if_pos pos]
  change machine.run 4 (.exec (iteration m args a i none) (.declare m.item false current)
    (.next (.block (update m)) (.scope (again m)))) = _
  rw [Machine.run, initialized (w := false) _ (element d item a) init]
  rfl

private theorem operation_eval {m : Program} (d : Distinct m) (args a i x) :
    (operation m).eval (inside m args a i x) = Arithmetic.applyOp m.op a x := by
  have left : (inside m args a i x).read m.acc = .ok a := by
    simp [inside, iteration, active, frame, outer, Env.read, d.itemAcc, d.indexAcc]
  have right : (inside m args a i x).read m.item = .ok x := by
    simp [inside, iteration, Env.read]
  simp only [operation, Expr.eval, left, right, bind, Except.bind]
  have h := Arithmetic.operator_agrees m.op a x
  generalize m.op = op at h ⊢
  cases op <;> exact h

private def atAdvance (m : Program) (args : List Value) (a : Value) (i : Nat) : State :=
  .exec (.scope (active m args a i)) advance (.scope (.next (loop m) (.scope (exit m))))

private theorem advance_index {m : Program} (d : Distinct m) (args a i) :
    machine.run 3 (atAdvance m args a i) = ([], atLoop m args a (i + 1)) := by
  let e := Env.scope (active m args a i)
  have ev : (Expr.unary .inc (.read "#0")).eval e = .ok (.bigint (i + 1 : Nat)) := by
    simp only [e, Expr.eval, Env.read, index_read d, Int.ofNat_add]
    rfl
  have write : e.write "#0" (.bigint (i + 1 : Nat)) = .ok (.scope (active m args a (i + 1))) := by
    simp [e, active, frame, Env.write, Env.update, Except.map, d.itemIndex]
  unfold e at write
  rw [atAdvance, advance, Machine.run, assigned, ev]
  simp only [bind, Except.bind, write]
  rfl

private theorem success {m : Program} (d : Distinct m) (args i) {a x b}
    (h : Arithmetic.applyOp m.op a x = .ok b) :
    machine.run 9 (atAssign m args a i x) = ([], atLoop m args b (i + 1)) := by
  let next := inside m args b i x
  have write : (inside m args a i x).write m.acc b = .ok next := by
    simp [next, inside, iteration, active, frame, outer, Env.write, Env.update, Except.map,
      d.itemAcc, d.indexAcc]
  have done : machine.run 6 (atAssign m args a i x) = ([], atAdvance m args b i) := by
    rw [atAssign, Machine.run, assigned, operation_eval d, h]
    simp only [bind, Except.bind, write]
    change machine.run 4 (.exec next (.evaluate (.read m.acc)) (.scope (.scope (again m)))) = _
    rw [Machine.run, evaluate _ (Env.read_write write)]
    rfl
  exact followed done (advance_index d args b i)

private theorem failure {m : Program} (d : Distinct m) (args i) {a x f}
    (h : Arithmetic.applyOp m.op a x = .error f) :
    machine.run 10 (atAssign m args a i x) = ([.threw f], .done) := by
  rw [atAssign, Machine.run, assigned, operation_eval d, h]
  rfl

private theorem next_element {m : Program} (d : Distinct m) (seen : List Value) (a x xs) :
    machine.run 6 (atLoop m (seen ++ x :: xs) a seen.length) =
      ([], atAssign m (seen ++ x :: xs) a seen.length x) := by
  apply fetch d
  · simp
  · simp [List.getElem?_append_right]

/-- Normal completion takes one final loop test and a return. An abrupt
completion fetches the failing item and unwinds through the loop frames. -/
def exitSteps : Except Fault Value → Nat
  | .ok _ => 7
  | .error _ => 16

/-- The vector still holds the entire original argument list. Its index
is the length of the prefix already folded, even on a failing iteration. -/
private theorem remaining {m : Program} (d : Distinct m) {a xs k r} (run : Runs m.op a xs k r)
    (seen : List Value) :
    machine.run (15 * k + exitSteps r) (atLoop m (seen ++ xs) a seen.length) =
      ([event r], .done) := by
  induction run generalizing seen with
  | done a =>
    rw [List.append_nil]
    exact finish d seen a
  | @fail a x xs f h =>
    have done := followed (next_element d seen a x xs) (failure d _ _ h)
    exact done
  | @step a x b xs k r h rest ih =>
    have first := followed (next_element d seen a x xs) (success d _ _ h)
    have tail := ih (seen ++ [x])
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at tail
    rw [Nat.mul_succ, Nat.add_comm (15 * k), Nat.add_assoc]
    exact followed first tail

/-- The successful prefix determines a sufficient number of local machine
transitions. Every operation on an individual primitive is atomic here. -/
theorem replay {bytes m args k r} (p : Parses bytes m)
    (run : Runs m.op (.bigint m.seed) args k r) :
    (start (target m args)).map (machine.run (30 + (15 * k + exitSteps r))) =
      some ([event r], .done) := by
  have d := distinct p
  have first := arrive d args
  cases h : start (target m args) with
  | none => simp [h] at first
  | some initial =>
    simp [h] at first
    exact congrArg some (followed first (remaining d run []))

theorem Runs.budget {op a xs k r} (run : Runs op a xs k r) :
    30 + (15 * k + exitSteps r) ≤ 37 + 15 * xs.length := by
  have length := run.count
  cases r <;> simp only [exitSteps] at * <;> omega

theorem replay_all {bytes m} (p : Parses bytes m) (args : List Value) :
    (start (target m args)).map (machine.run (37 + 15 * args.length)) =
      some ([event (eval m.op m.seed args)], .done) := by
  obtain ⟨k, run⟩ := runs m.op (.bigint m.seed) args
  let r := eval m.op m.seed args
  have first : (start (target m args)).map (machine.run (30 + (15 * k + exitSteps r))) =
      some ([event r], .done) := replay p run
  have time : 30 + (15 * k + exitSteps r) ≤ 37 + 15 * args.length := run.budget
  obtain ⟨extra, eq⟩ := Nat.exists_eq_add_of_le time
  have terminal : machine.run extra .done = ([], .done) := by cases extra <;> rfl
  cases h : start (target m args) with
  | none => simp [h] at first
  | some initial =>
    simp [h] at first
    rw [eq, Option.map, machine.run_add, first]
    simp only [terminal]
    rfl

theorem local_trace {bytes m} (p : Parses bytes m) (args : List Value) (ys : List Local.Event) :
    Local.Observes (target m args) ys ↔ ys = [event (eval m.op m.seed args)] := by
  have obs : Local.Observes (target m args) [event (eval m.op m.seed args)] :=
    (observes_iff ..).mpr ⟨_, replay_all p args⟩
  exact ⟨fun h => h.unique obs, fun h => h.symm ▸ obs⟩

def Correct (bytes : List UInt8) (name params acc item : String) (seed : Nat) (op : BigInt.Op)
    (f : List Value → Stmt) : Prop :=
  let m := Program.mk name params acc item seed op
  (parse bytes = some m ∧ f = target m) ∧ ∀ args : List Value,
    (∀ xs, ByteTrace bytes name args xs ↔
      xs = [.initialized, .resolved name, outcome (eval op seed args)]) ∧
    (∀ ys, Local.Observes (f args) ys ↔ ys = [event (eval op seed args)])

theorem certify {bytes name params acc item seed op f}
    (parsed : parse bytes = some ⟨name, params, acc, item, seed, op⟩)
    (generated : f = target ⟨name, params, acc, item, seed, op⟩) :
    Correct bytes name params acc item seed op f := by
  subst f
  have p := parse_iff.mp parsed
  exact ⟨⟨parsed, rfl⟩, fun args => ⟨byte_trace p args, local_trace p args⟩⟩

private def tagged : Except Unit Int → Except Fault Value
  | .ok a => .ok (.bigint a)
  | .error () => .error .rangeError

private theorem bigint_fold (op : BigInt.Op) (a : Int) (xs : List Int) :
    (xs.map Value.bigint).foldlM (Arithmetic.applyOp op) (.bigint a) =
      tagged (xs.foldlM (BigInt.applyOp op) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have op_eq : Arithmetic.applyOp op (.bigint a) (.bigint x) =
        tagged (BigInt.applyOp op a x) := by cases op <;> rfl
    rw [List.map_cons, List.foldlM_cons, List.foldlM_cons, op_eq]
    cases BigInt.applyOp op a x with
    | error => rfl
    | ok b => exact ih b

theorem fold_add (xs : List Int) (a : Int) :
    xs.foldlM (BigInt.applyOp .add) a = .ok (a + xs.sum) := by
  induction xs generalizing a with
  | nil => rw [List.sum_nil, Int.add_zero]; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.sum_cons, ← Int.add_assoc]
    exact ih (a + x)

theorem fold_sub (xs : List Int) (a : Int) :
    xs.foldlM (BigInt.applyOp .sub) a = .ok (a - xs.sum) := by
  induction xs generalizing a with
  | nil => rw [List.sum_nil, Int.sub_zero]; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.sum_cons, show a - (x + xs.sum) = a - x - xs.sum by omega]
    exact ih (a - x)

theorem fold_mul (xs : List Int) (a : Int) :
    xs.foldlM (BigInt.applyOp .mul) a = .ok (a * xs.foldr (· * ·) 1) := by
  induction xs generalizing a with
  | nil => rw [List.foldr_nil, Int.mul_one]; rfl
  | cons x xs ih =>
    rw [List.foldlM_cons, List.foldr_cons, ← Int.mul_assoc]
    exact ih (a * x)

theorem fold_error (op : BigInt.Op) (xs : List Int) (a : Int) :
    xs.foldlM (BigInt.applyOp op) a = .error () ↔
      (op = .div ∨ op = .rem) ∧ 0 ∈ xs := by
  induction xs generalizing a with
  | nil => simp [pure, Except.pure]
  | cons x xs ih =>
    rw [List.foldlM_cons, List.mem_cons]
    cases op <;> by_cases h : x = 0 <;>
      simp [BigInt.applyOp, h, Ne.symm, bind, Except.bind, ih]

private theorem append_text (s : List UInt16) (xs : List Value) :
    xs.foldlM (Arithmetic.applyOp .add) (.string s) = .ok (.string (s ++ xs.flatMap Value.text)) := by
  induction xs generalizing s with
  | nil => rw [List.flatMap_nil, List.append_nil]; rfl
  | cons x xs ih =>
    have app : Arithmetic.applyOp .add (.string s) x = .ok (.string (s ++ x.text)) := by
      cases x <;> rfl
    rw [List.foldlM_cons, List.flatMap_cons, ← List.append_assoc, app]
    exact ih (s ++ x.text)

namespace Correct

variable {bytes : List UInt8} {name params acc item : String} {seed : Nat} {op : BigInt.Op}
    {f : List Value → Stmt} (h : Correct bytes name params acc item seed op f)

include h

theorem grammar : Parses bytes ⟨name, params, acc, item, seed, op⟩ := parse_iff.mp h.1.1

theorem call (args : List Value) (r : Except Fault Value) :
    ByteTrace bytes name args [.initialized, .resolved name, outcome r] ↔
      Local.Observes (f args) [event r] := by
  rw [(h.2 args).1, (h.2 args).2]
  cases r <;> cases eval op seed args <;> simp [outcome, event, Arithmetic.outcome, Arithmetic.event]

theorem replay (args : List Value) :
    (start (f args)).map (machine.run (37 + 15 * args.length)) =
      some ([event (eval op seed args)], .done) := by
  rw [h.1.2]
  exact replay_all h.grammar args

theorem empty (ys : List Local.Event) :
    Local.Observes (f []) ys ↔ ys = [.returned (.bigint seed)] := (h.2 []).2 ys

/-- If a prefix throws, the remaining arguments cannot change the fault. -/
theorem short_circuit {args fault} (failed : eval op seed args = .error fault)
    (suffix : List Value) (ys : List Local.Event) :
    Local.Observes (f (args ++ suffix)) ys ↔ ys = [.threw fault] := by
  rw [(h.2 _).2, eval, List.foldlM_append, ← eval, failed]
  rfl

/-- A failed update stops machine execution after the successful prefix
and a fixed unwind cost, independently of the unvisited suffix. -/
theorem early_exit {seen b x fault} (ok : eval op seed seen = .ok b)
    (fail : Arithmetic.applyOp op b x = .error fault) (rest : List Value) :
    (start (f (seen ++ x :: rest))).map (machine.run (30 + (15 * seen.length + 16))) =
      some ([.threw fault], .done) := by
  rw [h.1.2]
  exact Fold.replay h.grammar (Runs.first_fault ok fail rest)

theorem bigints (xs : List Int) (ys : List Local.Event) :
    Local.Observes (f (xs.map Value.bigint)) ys ↔
      ys = [bigIntEvent (xs.foldlM (BigInt.applyOp op) seed)] := by
  rw [(h.2 _).2, eval, bigint_fold]
  cases xs.foldlM (BigInt.applyOp op) seed <;> rfl

theorem rangeError (xs : List Int) :
    Local.Observes (f (xs.map Value.bigint)) [.threw .rangeError] ↔
      (op = .div ∨ op = .rem) ∧ 0 ∈ xs := by
  rw [h.bigints, ← fold_error op xs seed]
  cases xs.foldlM (BigInt.applyOp op) seed <;> simp [bigIntEvent]

omit h

theorem sum (p : Correct bytes name params acc item 0 .add f) (xs : List Int) (ys : List Local.Event) :
    Local.Observes (f (xs.map Value.bigint)) ys ↔ ys = [.returned (.bigint xs.sum)] := by
  rw [p.bigints, fold_add, Int.ofNat_zero, Int.zero_add]
  rfl

theorem product (p : Correct bytes name params acc item 1 .mul f) (xs : List Int)
    (ys : List Local.Event) :
    Local.Observes (f (xs.map Value.bigint)) ys ↔ ys = [.returned (.bigint (xs.foldr (· * ·) 1))] := by
  rw [p.bigints, fold_mul, Int.ofNat_one, Int.one_mul]
  rfl

/-- After the first string operand the accumulator stays a string.
All remaining values contribute their UTF-16 text in order. -/
theorem concat (p : Correct bytes name params acc item seed .add f)
    (xs : List Int) (s : List UInt16) (rest : List Value) (ys : List Local.Event) :
    Local.Observes (f (xs.map Value.bigint ++ .string s :: rest)) ys ↔
      ys = [.returned (.string (((Value.bigint (seed + xs.sum)).text ++ s) ++ rest.flatMap Value.text))] := by
  rw [(p.2 _).2, eval, List.foldlM_append, bigint_fold, fold_add]
  simp only [tagged, bind, Except.bind, List.foldlM_cons, Arithmetic.applyOp, append_text]
  rfl

end Correct

set_option maxRecDepth 4096 in
example (xs : List Int) :
    ByteTrace ("export function total(...xs){let sum=0n;" ++
      "for(const x of xs){sum+=x;}return sum;}").toUTF8.data.toList "total" (xs.map Value.bigint)
      [.initialized, .resolved "total", .normal (.bigint xs.sum)] := by
  have cert : Correct ("export function total(...xs){let sum=0n;" ++
      "for(const x of xs){sum+=x;}return sum;}").toUTF8.data.toList "total" "xs" "sum" "x" 0 .add
      (target ⟨"total", "xs", "sum", "x", 0, .add⟩) :=
    certify (by decide +kernel) rfl
  exact (cert.call _ (.ok (.bigint xs.sum))).mpr ((cert.sum xs _).mpr rfl)

set_option maxRecDepth 4096 in
example (rest : List Value) :
    (start (target ⟨"quot", "$", "r", "x", 10, .div⟩
      (.bigint (-2) :: .bigint 0 :: rest))).map (machine.run 61) = some ([.threw .rangeError], .done) := by
  have cert : Correct ("export function quot( ... $ ){let r=(10n);" ++
      "for(const x of ($)){(r = (r / x));}return(r);}").toUTF8.data.toList "quot" "$" "r" "x" 10 .div
      (target ⟨"quot", "$", "r", "x", 10, .div⟩) :=
    certify (by decide +kernel) rfl
  exact cert.early_exit (seen := [.bigint (-2)]) (b := .bigint (-5)) (x := .bigint 0) rfl rfl rest

-- A loop-head binding shadows the rest array in its own initializer.
set_option maxRecDepth 4096 in
example : parse ("export function f(...xs){let a=1n;" ++
    "for(const xs of xs){a*=xs;}return a;}").toUTF8.data.toList = none := by decide +kernel

-- An ordinary array parameter would not contain all actual arguments.
set_option maxRecDepth 4096 in
example : parse ("export function f(xs){let a=1n;" ++
    "for(const x of xs){a*=x;}return a;}").toUTF8.data.toList = none := by decide +kernel

end Leaner.Source.Local.Fold
