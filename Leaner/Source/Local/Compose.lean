import Leaner.Source.Local.Named

/-!
One exported function calls a private module function. Both declarations
are hoisted and take two simple parameters. The helper body and the two
arguments are independently bound BigInt expressions. A direct call
requires the helper name to be visible in the caller. Each function
contains just one return statement with an explicit semicolon.
-/
namespace Leaner.Source.Local.Compose

structure Signature where
  name : String
  first : String
  second : String
  deriving Repr, DecidableEq

structure Program where
  caller : Signature
  helper : Signature
  body : BigInt.Term
  left : BigInt.Term
  right : BigInt.Term
  deriving Repr, DecidableEq

structure Parts where
  caller : Signature
  helper : Signature
  called : String
  body : List Char
  left : List Char
  right : List Char
  deriving Repr, DecidableEq

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span fun c => c.isAlphanum || c == '_' || c == '$'
  (String.mk name, rest)

private structure Declaration where
  exported : Bool
  header : Signature
  body : List Char

private def declaration (xs : List Char) : Option (Declaration × List Char) := do
  let (kw, xs) := word xs
  let exported := kw == "export"
  let (kw, xs) := if exported then word xs else (kw, xs)
  guard (kw == "function")
  let (name, xs) := word xs
  let '(' :: xs := Infix.trim xs | none
  let (x, xs) := word xs
  let ',' :: xs := Infix.trim xs | none
  let (y, xs) := word xs
  let ')' :: xs := Infix.trim xs | none
  guard ([name, x, y].all Infix.validName)
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "return")
  let xs := xs.dropWhile (fun c => c == ' ' || c == '\t')
  guard (!xs.head?.any (fun c => c == '\r' || c == '\n'))
  let (value, ';' :: xs) := xs.span (· != ';') | none
  let '}' :: rest := Infix.trim xs | none
  return (⟨exported, ⟨name, x, y⟩, value⟩, Infix.trim rest)

/-- Count grouping delimiters with arbitrary interleaved ASCII whitespace. -/
private def delimiters (d : Char) (xs : List Char) : Nat × List Char :=
  let (ds, rest) := xs.span (fun c =>
    c == d || c == ' ' || c == '\t' || c == '\r' || c == '\n')
  ((ds.filter (· == d)).length, rest)

/-- Consume closing delimiters from the end of the return expression. -/
private def close : Nat → List Char → Option (List Char)
  | 0, xs => some xs
  | k + 1, xs => do
    let ')' :: rest := Infix.trim xs | none
    close k rest

/-- Parentheses before the identifier can group either the reference or
the complete call. After removing these and the argument list delimiters,
the two operands must each parse completely. Commas are absent from the
arithmetic grammar, so only the separator is possible. -/
private def invocation (xs : List Char) : Option (String × List Char × List Char) := do
  let (opens, xs) := delimiters '(' xs
  let (name, xs) := word xs
  let (groups, xs) := delimiters ')' xs
  guard (groups ≤ opens)
  let '(' :: xs := xs | none
  let (l, ',' :: r) := xs.span (· != ',') | none
  let rest ← close (opens - groups + 1) r.reverse
  return (name, Infix.trim l, Infix.trim rest.reverse)

/-- Consume both declarations and every byte after them. -/
def splitModule (bytes : List UInt8) : Option Parts := do
  guard (bytes.all (· < 128))
  let (a, xs) ← declaration (bytes.map fun b => Char.ofNat b.toNat)
  let (b, []) ← declaration xs | none
  guard (a.exported != b.exported)
  let (caller, helper) := if a.exported then (a, b) else (b, a)
  let (called, left, right) ← invocation caller.body
  return ⟨caller.header, helper.header, called, helper.body, left, right⟩

/-- The only free reference is the direct call. Temporary names are
reserved in the compiler's invocation frame and cannot hide a parameter. -/
abbrev Parts.Valid (p : Parts) : Prop :=
  p.called = p.helper.name ∧ p.caller.name ≠ p.helper.name ∧
  p.caller.first ≠ p.helper.name ∧ p.caller.second ≠ p.helper.name ∧
  p.helper.first ≠ p.helper.second ∧ [p.caller.first, p.caller.second, "#0", "#1", "#2"].Nodup

def Signature.module (s : Signature) (text : List Char) : List UInt8 :=
  ("export function " ++ s.name ++ "(" ++ s.first ++ "," ++ s.second ++ "){return " ++
    String.mk text ++ ";}").toUTF8.data.toList

private def read (s : Signature) (text : List Char) : Option BigInt.Term := do
  let (entry, x, y, t) ← Named.parse (s.module text)
  if entry = s.name ∧ x = s.first ∧ y = s.second then some t else none

private theorem read_iff {s text t} :
    read s text = some t ↔ Named.parse (s.module text) = some (s.name, s.first, s.second, t) := by
  simp only [read, bind, Option.bind_eq_some]
  constructor
  · rintro ⟨⟨e, x, y, v⟩, parsed, h⟩
    split at h
    · rename_i valid
      obtain ⟨rfl, rfl, rfl⟩ := valid
      cases h
      exact parsed
    · cases h
  · exact fun h => ⟨_, h, by simp⟩

def parse (bytes : List UInt8) : Option Program := do
  let p ← splitModule bytes
  guard p.Valid
  let body ← read p.helper p.body
  let left ← read p.caller p.left
  let right ← read p.caller p.right
  return ⟨p.caller, p.helper, body, left, right⟩

/-- Each source fragment uses the signature of its enclosing function.
In particular, the helper cannot reach any of the caller's local cells. -/
def Binds (s : Signature) (text : List Char) (t : BigInt.Term) : Prop :=
  Named.parse (s.module text) = some (s.name, s.first, s.second, t)

theorem Binds.grammar {s text t} (h : Binds s text t) :
    ∃ xs, Named.Resolves (s.module text) s.name s.first s.second xs ∧
      Infix.Parses (Named.positional s.name xs) s.name t :=
  (Named.certify h rfl).grammar

inductive Parses (bytes : List UInt8) : Program → Prop where
  | call {p body left right} (split : splitModule bytes = some p) (valid : p.Valid)
      (helper : Binds p.helper p.body body)
      (first : Binds p.caller p.left left) (second : Binds p.caller p.right right) :
      Parses bytes ⟨p.caller, p.helper, body, left, right⟩

theorem parse_iff {bytes m} : parse bytes = some m ↔ Parses bytes m := by
  simp only [parse, bind, Option.bind_eq_some, read_iff]
  constructor
  · rintro ⟨p, split, _, checked, body, helper, left, first, right, second, h⟩
    cases h
    have valid : p.Valid := by
      by_cases ok : p.Valid
      · exact ok
      · simp [guard, ok] at checked
    exact .call split valid helper first second
  · intro h
    cases h with
    | call split valid helper first second =>
      exact ⟨_, split, (), by simp [guard, valid], _, helper, _, first, _, second, rfl⟩

theorem Parses.unique {bytes m n} (h : Parses bytes m) (g : Parses bytes n) : m = n :=
  Option.some.inj ((parse_iff.mpr h).symm.trans (parse_iff.mpr g))

/-- The path records which arguments succeeded before a possible abrupt
completion. Only the third alternative enters a fresh helper frame. -/
inductive Path where
  | leftFault
  | rightFault (first : Int)
  | invoked (first second : Int)
  deriving Repr, DecidableEq

/-- Argument evaluation is left to right and strict, even if the body
ignores one or both formal parameters. -/
inductive Executes (m : Program) (a : BigInt.Args) : Path → Except Unit Int → Prop where
  | leftFault (first : m.left.eval a = .error ()) :
      Executes m a .leftFault (.error ())
  | rightFault {x} (first : m.left.eval a = .ok x) (second : m.right.eval a = .error ()) :
      Executes m a (.rightFault x) (.error ())
  | invoked {x y r} (first : m.left.eval a = .ok x) (second : m.right.eval a = .ok y)
      (helper : m.body.eval ⟨x, y⟩ = r) :
      Executes m a (.invoked x y) r

def Program.path (m : Program) (a : BigInt.Args) : Path :=
  match m.left.eval a with
  | .error () => .leftFault
  | .ok x => match m.right.eval a with
    | .error () => .rightFault x
    | .ok y => .invoked x y

def eval (body left right : BigInt.Term) (a : BigInt.Args) : Except Unit Int := do
  let x ← left.eval a
  let y ← right.eval a
  body.eval ⟨x, y⟩

def Program.eval (m : Program) := Compose.eval m.body m.left m.right

theorem executes_iff {m a p r} :
    Executes m a p r ↔ p = m.path a ∧ r = m.eval a := by
  constructor
  · intro h
    cases h with
    | leftFault h => simp [Program.path, Program.eval, eval, h]; rfl
    | rightFault h g => simp [Program.path, Program.eval, eval, h, g]; rfl
    | invoked h g e => simp [Program.path, Program.eval, eval, h, g]; exact e.symm
  · rintro ⟨rfl, rfl⟩
    unfold Program.path Program.eval eval
    cases h : m.left.eval a with
    | error => exact .leftFault h
    | ok x =>
      cases g : m.right.eval a with
      | error => exact .rightFault h g
      | ok y => exact .invoked h g rfl

/-- Initializing this closed module creates the two declarations without
evaluating either body. Calling the export emits no helper-resolution
or external event. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args) (xs : List BigInt.Event) :
    Prop :=
  ∃ m p r, Parses bytes m ∧ m.caller.name = entry ∧ Executes m a p r ∧
    xs = [.initialized, .resolved entry, BigInt.outcome r]

theorem byte_trace {bytes m} (h : Parses bytes m) (a : BigInt.Args) (xs : List BigInt.Event) :
    ByteTrace bytes m.caller.name a xs ↔
      xs = [.initialized, .resolved m.caller.name, BigInt.outcome (m.eval a)] := by
  constructor
  · rintro ⟨other, _, r, parsed, _, ev, rfl⟩
    obtain rfl := parsed.unique h
    rw [(executes_iff.mp ev).2]
  · exact fun eq => ⟨m, _, _, h, rfl, executes_iff.mpr ⟨rfl, rfl⟩, eq⟩

private def operator : BigInt.Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

private def expr (s : Signature) : BigInt.Term → Expr
  | .first => .read s.first
  | .second => .read s.second
  | .lit x => .lit (.bigint x)
  | .binary op l r => .bin (operator op) (expr s l) (expr s r)

private def result : Except Unit Int → Except Fault Value
  | .ok x => .ok (.bigint x)
  | .error () => .error .rangeError

/-- The caller's temporary cells and the callee's separate parameter
scope are immaterial provided these two lookups resolve. -/
private theorem expr_eval {s : Signature} {env : Env} {a : BigInt.Args}
    (first : env.read s.first = .ok (.bigint a.first))
    (second : env.read s.second = .ok (.bigint a.second)) (t : BigInt.Term) :
    (expr s t).eval env = result (t.eval a) := by
  induction t with
  | first => exact first
  | second => exact second
  | lit => rfl
  | binary op l r hl hr =>
    rw [expr, Expr.eval, hl, hr, BigInt.Term.eval]
    cases l.eval a with
    | error => rfl
    | ok x =>
      cases r.eval a with
      | error => rfl
      | ok y => cases op <;> rfl

private def arguments : List Expr := [.read "#0", .read "#1"]

private def invoke (m : Program) : Stmt :=
  .seq (.call "#2" m.helper.name arguments) (.ret (.read "#2"))

private def deliver (m : Program) : Stmt :=
  .seq (.declare "#2" true (.lit .undefined)) (invoke m)

private def rightArg (m : Program) : Stmt :=
  .declare "#1" false (expr m.caller m.right)

private def entry (m : Program) (args : List Value) : Stmt :=
  .seq (.declare m.caller.first true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare m.caller.second true (.lit (args[1]?.getD .undefined)))
      (.seq (.seq (.declare "#0" false (expr m.caller m.left)) (rightArg m)) (deliver m)))

private def params (m : Program) := [m.helper.first, m.helper.second]

private def helper (m : Program) : Stmt := .ret (expr m.helper m.body)

/-- Exactly the compiler's shared function table, entry bindings, two
immutable argument slots and one mutable call result. -/
def target (m : Program) (args : List Value) : Stmt :=
  .withFunction m.helper.name (params m) (helper m) (entry m args)

private def top (m : Program) : Kont :=
  .scope (.definition m.helper.name (params m) (helper m) (.scope .halt))

private def frame (m : Program) (first second left right dest : Option Value) : Env :=
  .bind m.caller.first true first (.bind m.caller.second true second
    (.bind "#0" false left (.bind "#1" false right (.bind "#2" true dest
      (.scope (.scope .empty))))))

private def caller (m : Program) (a : BigInt.Args) :=
  frame m (some (.bigint a.first)) (some (.bigint a.second))

private structure Distinct (m : Program) : Prop where
  params : m.helper.first ≠ m.helper.second
  pair : m.caller.first ≠ m.caller.second
  x0 : m.caller.first ≠ "#0"
  x1 : m.caller.first ≠ "#1"
  x2 : m.caller.first ≠ "#2"
  y0 : m.caller.second ≠ "#0"
  y1 : m.caller.second ≠ "#1"
  y2 : m.caller.second ≠ "#2"

private theorem distinct {bytes m} (h : Parses bytes m) : Distinct m := by
  cases h with
  | call _ valid _ _ _ =>
    obtain ⟨_, _, _, _, params, hd⟩ := valid
    simp at hd
    obtain ⟨⟨pair, x0, x1, x2⟩, y0, y1, y2⟩ := hd
    exact ⟨params, pair, x0, x1, x2, y0, y1, y2⟩

private theorem checked {m : Program} (d : Distinct m) (args : List Value) :
    (target m args).valid false = true := by
  change (decide ([m.helper.first, m.helper.second].Nodup) && true &&
    (decide ([m.caller.first, m.caller.second, "#0", "#1", "#2"].Nodup) && true &&
      (decide ([m.caller.second, "#0", "#1", "#2"].Nodup) && true && true))) = true
  simp [d.params, d.pair, d.x0, d.x1, d.x2, d.y0, d.y1, d.y2]

private theorem caller_eval {m : Program} (d : Distinct m) (a : BigInt.Args) (left right dest)
    (t : BigInt.Term) :
    (expr m.caller t).eval (caller m a left right dest) = result (t.eval a) := by
  apply expr_eval
  · simp [caller, frame, Env.read]
  · simp [caller, frame, Env.read, d.pair]

private theorem declaration_step (env : Env) (k : Kont) (name : String) (w : Bool) (e : Expr) :
    machine.step (.exec env (.declare name w e) k) =
      some ([], match (do env.init name (← e.eval env)) with
        | .ok new => .unwind new .normal k
        | .error f => .unwind env (.thrown f) k) := rfl

private theorem initialized {env next : Env} {name : String} {w : Bool} {e : Expr} {v : Value}
    (k : Kont) (eval : e.eval env = .ok v) (init : env.init name v = .ok next) :
    machine.step (.exec env (.declare name w e) k) = some ([], .unwind next .normal k) := by
  rw [declaration_step, eval]
  simp only [bind, Except.bind, init]

private def beforeLeft (m : Program) (a : BigInt.Args) : State :=
  .exec (caller m a none none none) (.declare "#0" false (expr m.caller m.left))
    (.next (rightArg m) (.next (deliver m) (top m)))

private def beforeRight (m : Program) (a : BigInt.Args) (x : Int) : State :=
  .exec (caller m a (some (.bigint x)) none none) (rightArg m) (.next (deliver m) (top m))

private def ready (m : Program) (a : BigInt.Args) (x y : Int) : Env :=
  caller m a (some (.bigint x)) (some (.bigint y)) (some .undefined)

private def request (m : Program) (a : BigInt.Args) (x y : Int) : State :=
  .exec (ready m a x y) (.call "#2" m.helper.name arguments)
    (.next (.ret (.read "#2")) (top m))

private def inside (m : Program) (a : BigInt.Args) (x y : Int) : State :=
  enter (bindParams (params m) [.bigint x, .bigint y]) (helper m)
    (.callReturn (ready m a x y) "#2" (.next (.ret (.read "#2")) (top m)))

private theorem begin_call {m : Program} (d : Distinct m) (a : BigInt.Args) :
    (start (target m [.bigint a.first, .bigint a.second])).map (machine.run 9) =
      some ([], beforeLeft m a) := by
  let env := frame m none none none none none
  let half := frame m (some (.bigint a.first)) none none none none
  let first := Expr.lit (.bigint a.first)
  let second := Expr.lit (.bigint a.second)
  have p : env.init m.caller.first (.bigint a.first) = .ok half := by
    simp [env, half, frame, Env.init, Env.update]
  have q : half.init m.caller.second (.bigint a.second) = .ok (caller m a none none none) := by
    simp [half, caller, frame, Env.init, Env.update, d.pair, Except.map]
  rw [start, if_pos (checked d _)]
  let remaining := Stmt.seq (.seq (.declare "#0" false (expr m.caller m.left)) (rightArg m))
    (deliver m)
  let rest := Stmt.seq (.declare m.caller.second true second) remaining
  change some (machine.run 7 (.exec env (.declare m.caller.first true first)
    (.next rest (top m)))) = _
  rw [Machine.run, initialized (w := true) (e := first) _ rfl p]
  change some (machine.run 4 (.exec half (.declare m.caller.second true second)
    (.next remaining (top m)))) = _
  rw [Machine.run, initialized (w := true) (e := second) _ rfl q]
  rfl

private theorem left_ok {m a x} (d : Distinct m) (h : m.left.eval a = .ok x) :
    machine.run 2 (beforeLeft m a) = ([], beforeRight m a x) := by
  have ev := caller_eval d a none none none m.left
  rw [h] at ev
  have init : (caller m a none none none).init "#0" (.bigint x) =
      .ok (caller m a (some (.bigint x)) none none) := by
    simp [caller, frame, Env.init, Env.update, d.x0, d.y0, Except.map]
  rw [beforeLeft, Machine.run, initialized (w := false) _ ev init]
  rfl

private theorem right_ok {m a y} (d : Distinct m) (x : Int) (h : m.right.eval a = .ok y) :
    machine.run 6 (beforeRight m a x) = ([], request m a x y) := by
  let left := some (Value.bigint x)
  let right := some (Value.bigint y)
  have ev := caller_eval d a left none none m.right
  rw [h] at ev
  have init : (caller m a left none none).init "#1" (.bigint y) =
      .ok (caller m a left right none) := by
    simp [caller, frame, Env.init, Env.update, d.x1, d.y1, right, Except.map]
  have dest : (caller m a left right none).init "#2" .undefined = .ok (ready m a x y) := by
    simp [caller, ready, frame, Env.init, Env.update, d.x2, d.y2, left, right, Except.map]
  rw [beforeRight, rightArg, Machine.run, initialized (w := false) _ ev init]
  change machine.run 3 (.exec (caller m a left right none) (.declare "#2" true (.lit .undefined))
    (.next (invoke m) (top m))) = _
  rw [Machine.run, initialized (w := true) (e := .lit .undefined) _ rfl dest]
  rfl

private theorem enter_helper {m : Program} (d : Distinct m) (a : BigInt.Args) (x y : Int) :
    machine.run 1 (request m a x y) = ([], inside m a x y) := by
  have resolved : (Kont.next (.ret (.read "#2")) (top m)).lookup m.helper.name =
      some (params m, helper m) := by simp [top, Kont.lookup]
  have evaluated : arguments.mapM (Expr.eval (ready m a x y)) = .ok [.bigint x, .bigint y] := by
    simp [arguments, List.mapM, List.mapM.loop, Expr.eval, ready, caller, frame, Env.read,
      d.x0, d.y0, d.x1, d.y1, bind, Except.bind]
    rfl
  rw [request, Machine.run, call_enter "#2" resolved evaluated]
  rfl

def pending : Except Unit Int → State
  | .ok z => .unwind .empty (.returned (.bigint z)) .halt
  | .error () => .unwind .empty (.thrown .rangeError) .halt

private theorem left_failed {m a} (d : Distinct m) (h : m.left.eval a = .error ()) :
    machine.run 6 (beforeLeft m a) = ([], pending (.error ())) := by
  rw [beforeLeft, Machine.run, declaration_step, caller_eval d, h]
  rfl

private theorem right_failed {m a} (d : Distinct m) (x : Int) (h : m.right.eval a = .error ()) :
    machine.run 5 (beforeRight m a x) = ([], pending (.error ())) := by
  rw [beforeRight, rightArg, Machine.run, declaration_step, caller_eval d, h]
  rfl

private theorem ret_step (env : Env) (e : Expr) (k : Kont) :
    machine.step (.exec env (.ret e) k) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) k
        | .error f => .unwind env (.thrown f) k) := rfl

private theorem call_return {saved next : Env} {v : Value}
    (env : Env) (k : Kont) (h : saved.write "#2" v = .ok next) :
    machine.step (.unwind env (.returned v) (.callReturn saved "#2" k)) =
      some ([], .unwind next .normal k) := by
  have edge : machine.step (.unwind env (.returned v) (.callReturn saved "#2" k)) =
      some ([], match saved.write "#2" v with
        | .ok new => .unwind new .normal k
        | .error f => .unwind saved (.thrown f) k) := rfl
  rw [edge, h]

private theorem return_to_caller {m : Program} (d : Distinct m) (a : BigInt.Args)
    (x y z : Int) (env : Env) :
    machine.run 6 (.unwind env (.returned (.bigint z))
        (.callReturn (ready m a x y) "#2" (.next (.ret (.read "#2")) (top m)))) =
      ([], pending (.ok z)) := by
  let next := caller m a (some (.bigint x)) (some (.bigint y)) (some (.bigint z))
  have write : (ready m a x y).write "#2" (.bigint z) = .ok next := by
    simp [ready, next, caller, frame, Env.write, Env.update, d.x2, d.y2, Except.map]
  rw [Machine.run, call_return _ _ write]
  change machine.run 4 (.exec next (.ret (.read "#2")) (top m)) = _
  rw [Machine.run, ret_step, Expr.eval, Env.read_write write]
  rfl

private def helperSteps : Except Unit Int → Nat
  | .ok _ => 8
  | .error () => 7

private theorem helper_run {m : Program} (d : Distinct m) (a : BigInt.Args)
    {x y : Int} {r : Except Unit Int} (h : m.body.eval ⟨x, y⟩ = r) :
    machine.run (helperSteps r) (inside m a x y) = ([], pending r) := by
  let inner := Env.scope (bindParams (params m) [.bigint x, .bigint y])
  have ev : (expr m.helper m.body).eval inner = result r := by
    rw [← h]
    apply expr_eval
    · simp [inner, bindParams, params, Env.read]
    · simp [inner, bindParams, params, Env.read, d.params]
  let k := Kont.callReturn (ready m a x y) "#2" (.next (.ret (.read "#2")) (top m))
  change machine.run (helperSteps r) (.exec inner (.ret (expr m.helper m.body)) (.scope k)) = _
  cases r with
  | error =>
    rw [helperSteps, Machine.run, ret_step, ev]
    rfl
  | ok z =>
    rw [helperSteps, Machine.run, ret_step, ev]
    exact return_to_caller d a x y z inner.leave

private theorem followed {s t u : State} {n k : Nat} {ys : List Local.Event}
    (first : machine.run n s = ([], t)) (second : machine.run k t = (ys, u)) :
    machine.run (n + k) s = (ys, u) := by
  rw [machine.run_add, first]
  exact second

private theorem continued {initial : Option State} {t u : State} {n k : Nat}
    {ys : List Local.Event} (first : initial.map (machine.run n) = some ([], t))
    (second : machine.run k t = (ys, u)) :
    initial.map (machine.run (n + k)) = some (ys, u) := by
  cases initial with
  | none => cases first
  | some s => exact congrArg some (followed (s := s) (n := n) (Option.some.inj first) second)

/-- Number of silent local transitions before the final return or throw.
These counts refer to this Lean machine. BigInt arithmetic is primitive
and there is no claimed bound on implementation time. -/
def Path.silentSteps : Path → Except Unit Int → Nat
  | .leftFault, _ => 15
  | .rightFault _, _ => 16
  | .invoked .., .error () => 25
  | .invoked .., .ok _ => 26

/-- Reaching the last silent state witnesses which evaluation path ran,
even when all three possible failure sites would throw RangeError. -/
theorem replay {bytes m a p r} (parsed : Parses bytes m) (ev : Executes m a p r) :
    (start (target m [.bigint a.first, .bigint a.second])).map
      (machine.run (p.silentSteps r)) = some ([], pending r) := by
  have d := distinct parsed
  have begin := begin_call d a
  cases ev with
  | leftFault h => exact continued begin (left_failed d h)
  | @rightFault x h g => exact continued begin (followed (left_ok d h) (right_failed d x g))
  | @invoked x y r h g e =>
    have run := continued begin (followed (left_ok d h) (followed (right_ok d x g)
      (followed (enter_helper d a x y) (helper_run d a e))))
    cases r <;> exact run

theorem local_trace {bytes m} (parsed : Parses bytes m) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (target m [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (m.eval a)] := by
  have ev : Executes m a (m.path a) (m.eval a) := executes_iff.mpr ⟨rfl, rfl⟩
  have final (r) : machine.run 1 (pending r) = ([bigIntEvent r], .done) := by cases r <;> rfl
  have observed : Local.Observes (target m [.bigint a.first, .bigint a.second])
      [bigIntEvent (m.eval a)] :=
    (observes_iff ..).mpr ⟨_, continued (replay parsed ev) (final _)⟩
  exact ⟨fun h => h.unique observed, fun h => h.symm ▸ observed⟩

def Correct (bytes : List UInt8) (name x y callee u v : String) (body left right : BigInt.Term)
    (f : List Value → Stmt) : Prop :=
  let m := Program.mk ⟨name, x, y⟩ ⟨callee, u, v⟩ body left right
  (parse bytes = some m ∧ f = target m) ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes name a xs ↔
      xs = [.initialized, .resolved name, BigInt.outcome (eval body left right a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (eval body left right a)])

theorem certify {bytes name x y callee u v body left right f}
    (parsed : parse bytes = some ⟨⟨name, x, y⟩, ⟨callee, u, v⟩, body, left, right⟩)
    (generated : f = target ⟨⟨name, x, y⟩, ⟨callee, u, v⟩, body, left, right⟩) :
    Correct bytes name x y callee u v body left right f := by
  subst f
  have h := parse_iff.mp parsed
  exact ⟨⟨parsed, rfl⟩, fun a => ⟨byte_trace h a, local_trace h a⟩⟩

namespace Correct

variable {bytes : List UInt8} {name x y callee u v : String} {body left right : BigInt.Term}
    {f : List Value → Stmt} (h : Correct bytes name x y callee u v body left right f)

include h

theorem grammar : Parses bytes ⟨⟨name, x, y⟩, ⟨callee, u, v⟩, body, left, right⟩ :=
  parse_iff.mp h.1.1

theorem call (a : BigInt.Args) (r : Except Unit Int) :
    ByteTrace bytes name a [.initialized, .resolved name, BigInt.outcome r] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases r <;> cases eval body left right a <;> simp [BigInt.outcome, bigIntEvent]

theorem replay {a p r}
    (ev : Executes ⟨⟨name, x, y⟩, ⟨callee, u, v⟩, body, left, right⟩ a p r) :
    (start (f [.bigint a.first, .bigint a.second])).map (machine.run (p.silentSteps r)) =
      some ([], pending r) := by
  rw [h.1.2]
  exact Compose.replay h.grammar ev

theorem executes {a p r}
    (ev : Executes ⟨⟨name, x, y⟩, ⟨callee, u, v⟩, body, left, right⟩ a p r) :
    Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] :=
  (h.call a r).mp ⟨_, _, _, h.grammar, rfl, ev, rfl⟩

/-- Once the arguments have succeeded, any separately certified version
of the helper on the saved BigInts has the same trace. This allows a
proof about the helper to be reused at the call site. -/
theorem transfer {helperBytes g} (standalone : Named.Correct helperBytes callee u v body g)
    {a saved : BigInt.Args} (first : left.eval a = .ok saved.first)
    (second : right.eval a = .ok saved.second) (ys : List Local.Event) :
    Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      Local.Observes (g [.bigint saved.first, .bigint saved.second]) ys := by
  rw [(h.2 a).2, (standalone.2 saved).2, eval, first, second]
  rfl

end Correct

private def product : Program :=
  ⟨⟨"total", "a", "b"⟩, ⟨"mul", "x", "y"⟩, .binary .mul .first .second, .first, .second⟩

set_option maxRecDepth 4096 in
private theorem checked_product :
    Correct ("function mul(x,y){return x*y;} " ++
      "export function total(a,b){return mul(a,b);}").toUTF8.data.toList
      "total" "a" "b" "mul" "x" "y" (.binary .mul .first .second) .first .second (target product) :=
  certify (by decide) rfl

example (x y : Int) : Local.Observes (target product [.bigint x, .bigint y])
    [.returned (.bigint (x * y))] :=
  checked_product.executes (a := ⟨x, y⟩) (p := .invoked x y) (r := .ok (x * y))
    (.invoked rfl rfl rfl)

-- Forward declaration and overlapping parameter names. All three sites
-- can throw RangeError, but the saved arguments and paths differ.
private def ratio : Program :=
  ⟨⟨"run", "x", "y"⟩, ⟨"divide", "x", "y"⟩, .binary .div .first .second,
    .binary .div (.lit 1) .first, .binary .rem (.lit 4) .second⟩

set_option maxRecDepth 4096 in
private theorem checked_ratio :
    Correct ("export function run(x,y){return ((divide)(1n/x,4n%y));}\n" ++
      "function divide(x,y){return x/y;}").toUTF8.data.toList
      "run" "x" "y" "divide" "x" "y" ratio.body ratio.left ratio.right (target ratio) :=
  certify (by decide) rfl

example (y : Int) :
    (start (target ratio [.bigint 0, .bigint y])).map (machine.run 15) =
      some ([], pending (.error ())) :=
  checked_ratio.replay (a := ⟨0, y⟩) (p := .leftFault) (r := .error ()) (.leftFault rfl)

example :
    (start (target ratio [.bigint 1, .bigint 0])).map (machine.run 16) =
      some ([], pending (.error ())) :=
  checked_ratio.replay (a := ⟨1, 0⟩) (p := .rightFault 1) (r := .error ()) (.rightFault rfl rfl)

example :
    (start (target ratio [.bigint 1, .bigint 2])).map (machine.run 25) =
      some ([], pending (.error ())) :=
  checked_ratio.replay (a := ⟨1, 2⟩) (p := .invoked 1 0) (r := .error ()) (.invoked rfl rfl rfl)

-- The caller parameter shadows the module's helper declaration.
set_option maxRecDepth 4096 in
example : parse ("function f(a,b){return a;}" ++
    "export function g(f,y){return f(y,y);}").toUTF8.data.toList = none := by decide

-- A line break in this position makes the call unreachable.
set_option maxRecDepth 4096 in
example : parse ("function f(a,b){return a;}" ++
    "export function g(x,y){return\nf(x,y);}").toUTF8.data.toList = none := by decide

end Leaner.Source.Local.Compose
