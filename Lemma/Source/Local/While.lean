import Lemma.Source.Local.Infix
import Lemma.Source.Local.Calls

/-!
Strict single-export modules with a mutable BigInt accumulator. The guard
is a comparison with zero, and the body updates the accumulator before
decrementing its positive counter. Both source execution and the replay
bound below assume sufficient resources for mathematical BigInt operations.
-/
namespace Lemma.Source.Local.While

inductive Decrement where
  | postfix | predec | subtract
  deriving Repr, DecidableEq

structure Program where
  name : String
  counter : String
  acc : String
  seed : Nat
  op : BigInt.Op
  dec : Decrement
  deriving Repr, DecidableEq

private abbrev Reader (α : Type) := List Char → Option (α × List Char)

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span fun c => c.isAlphanum || c == '_' || c == '$'
  (String.mk name, rest)

private def horizontal (xs : List Char) := xs.dropWhile fun c => c == ' ' || c == '\t'

/-- Parentheses can surround a reference or an entire expression. Leave
spaces after the final delimiter intact to check postfix decrements. -/
private def group {α : Type} (base : Reader α) : Nat → Reader α
  | 0 => fun _ => none
  | n + 1 => fun xs =>
    let xs := Infix.trim xs
    base xs <|> (do
      let '(' :: xs := xs | none
      let (result, tail) ← group base n xs
      let ')' :: rest := Infix.trim tail | none
      return (result, rest))

private def grouped {α : Type} (base : Reader α) : Reader α := fun xs =>
  group base (xs.length + 1) xs

private def reference (name : String) : Reader Unit := grouped fun xs => do
  let (id, rest) := word xs
  guard (id == name)
  return ((), rest)

private def number (n : Nat) : Reader Unit := fun xs => do
  let (literal, rest) ← grouped Infix.literal xs
  guard (literal == n)
  return ((), rest)

def header (bytes : List UInt8) : Option ((String × String × String × Nat) × List Char) := do
  guard (bytes.all (· < 128))
  let (kw, xs) := word (bytes.map fun b => Char.ofNat b.toNat)
  guard (kw == "export")
  let (kw, xs) := word xs
  guard (kw == "function")
  let (name, xs) := word xs
  let '(' :: xs := Infix.trim xs | none
  let (x, xs) := word xs
  let ')' :: xs := Infix.trim xs | none
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "let")
  let (y, xs) := word xs
  guard ([name, x, y].all Infix.validName)
  let '=' :: xs := Infix.trim xs | none
  let (seed, xs) ← grouped Infix.literal xs
  let ';' :: rest := Infix.trim xs | none
  return ((name, x, y, seed), rest)

private def positive (x : String) : Reader Unit := grouped fun xs => do
  let (_, xs) ← reference x xs
  let '>' :: xs := Infix.trim xs | none
  number 0 xs

def condition (x : String) (xs : List Char) : Option (List Char) := do
  let (kw, xs) := word xs
  guard (kw == "while")
  let '(' :: xs := Infix.trim xs | none
  let (_, xs) ← positive x xs
  let ')' :: xs := Infix.trim xs | none
  let '{' :: rest := Infix.trim xs | none
  return rest

private def operator (c : Char) : Option BigInt.Op :=
  Infix.Layer.product.operator c <|> Infix.Layer.sum.operator c

/-- For a simple writable local, `a *= n` and `a = a * n` have the same
effect. The same reader also handles `n -= 1n` and `n = n - 1n`. -/
private def assignment (lhs : String) (rhs : Reader Unit) : Reader BigInt.Op := fun xs => do
  let (_, xs) ← reference lhs xs
  match Infix.trim xs with
  | c :: '=' :: rest => do
    let op ← operator c
    let (_, rest) ← rhs rest
    return (op, rest)
  | '=' :: rest => grouped (fun xs => do
    let (_, xs) ← reference lhs xs
    let c :: xs := Infix.trim xs | none
    let op ← operator c
    let (_, rest) ← rhs xs
    return (op, rest)) rest
  | _ => none

private def statement {α : Type} (base : Reader α) : Reader α := fun xs => do
  let (result, xs) ← grouped base xs
  let ';' :: rest := Infix.trim xs | none
  return (result, rest)

def accumulate (x y : String) : Reader BigInt.Op := statement (assignment y (reference x))

def decrement (x : String) : Reader Decrement := statement fun xs => do
  match xs with
  | '-' :: '-' :: rest => do
    let (_, rest) ← reference x rest
    return (.predec, rest)
  | _ =>
    (do
      let (_, rest) ← reference x xs
      let '-' :: '-' :: rest := horizontal rest | none
      return (.postfix, rest)) <|> (do
      let (.sub, rest) ← assignment x (number 1) xs | none
      return (.subtract, rest))

def finish (y : String) (xs : List Char) : Option Unit := do
  let '}' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "return")
  guard (!(horizontal xs).head?.any fun c => c == '\r' || c == '\n')
  let (_, rest) ← reference y xs
  guard (Infix.complete (Infix.trim rest))

def parse (bytes : List UInt8) : Option Program := do
  let ((name, x, y, seed), xs) ← header bytes
  guard ["#0", x, y].Nodup
  let xs ← condition x xs
  let (op, xs) ← accumulate x y xs
  let (dec, xs) ← decrement x xs
  finish y xs
  return ⟨name, x, y, seed, op, dec⟩

/-- All suffixes must line up. The guard, update, decrement and return
refer to the same two distinct bindings. The compiler's hidden postfix
temporary cannot shadow either binding. -/
inductive Parses (bytes : List UInt8) : Program → Prop where
  | loop {name x y seed op dec first second third fourth}
      (decl : header bytes = some ((name, x, y, seed), first))
      (distinct : ["#0", x, y].Nodup)
      (test : condition x first = some second)
      (update : accumulate x y second = some (op, third))
      (decrease : decrement x third = some (dec, fourth))
      (exit : finish y fourth = some ()) :
      Parses bytes ⟨name, x, y, seed, op, dec⟩

theorem parse_iff {bytes m} : parse bytes = some m ↔ Parses bytes m := by
  simp only [parse, bind, Option.bind_eq_some]
  constructor
  · rintro ⟨⟨⟨name, x, y, seed⟩, first⟩, decl, _, checked, second, test, ⟨op, third⟩, update,
      ⟨dec, fourth⟩, decrease, ⟨⟩, exit, h⟩
    cases h
    have distinct : ["#0", x, y].Nodup := by
      by_cases ok : ["#0", x, y].Nodup
      · exact ok
      · simp [guard, ok] at checked
    exact .loop decl distinct test update decrease exit
  · intro h
    cases h with
    | loop decl distinct test update decrease exit =>
      exact ⟨_, decl, (), by simp [guard, distinct], _, test, _, update, _, decrease, (), exit, rfl⟩

theorem Parses.unique {bytes m k} (left : Parses bytes m) (right : Parses bytes k) : m = k :=
  Option.some.inj ((parse_iff.mpr left).symm.trans (parse_iff.mpr right))

/-- Source rules count iterations, independently of any target states.
Only a strictly positive counter is used as an operand. In particular
division and remainder cannot raise a zero-divisor exception here. -/
inductive Runs (op : BigInt.Op) : Int → Int → Nat → Int → Prop where
  | stop {n a} (done : n ≤ 0) : Runs op n a 0 a
  | step {n a b k r} (pos : 0 < n) (update : BigInt.applyOp op a n = .ok b)
      (rest : Runs op (n - 1) b k r) : Runs op n a (k + 1) r

private def combine (op : BigInt.Op) (a n : Int) : Int :=
  match op with
  | .add => a + n
  | .sub => a - n
  | .mul => a * n
  | .div => a.tdiv n
  | .rem => a.tmod n

private theorem combine_ok (op : BigInt.Op) (a : Int) {n : Int} (pos : 0 < n) :
    BigInt.applyOp op a n = .ok (combine op a n) := by
  cases op <;> simp [BigInt.applyOp, combine, Int.ne_of_gt pos]

def reduce (op : BigInt.Op) : Nat → Int → Int
  | 0, a => a
  | k + 1, a => reduce op k (combine op a (k + 1 : Nat))

private theorem nat_runs (op : BigInt.Op) (n : Nat) (a : Int) :
    Runs op n a n (reduce op n a) := by
  induction n generalizing a with
  | zero => exact .stop (by decide)
  | succ n ih =>
    refine .step (by omega) (combine_ok op a (by omega)) ?_
    rw [show (↑(n + 1 : Nat) : Int) - 1 = n by omega]
    exact ih _

/-- Every input terminates with a unique result and a unique iteration
count, including zero iterations for all negative inputs. -/
theorem runs_iff {op n a k r} : Runs op n a k r ↔ k = n.toNat ∧ r = reduce op k a := by
  constructor
  · intro h
    induction h with
    | stop done => exact ⟨by omega, rfl⟩
    | @step n a b k r pos update rest ih =>
      rw [combine_ok op a pos] at update
      cases update
      refine ⟨by omega, ?_⟩
      rw [reduce, show (↑(k + 1 : Nat) : Int) = n by omega]
      exact ih.2
  · rintro ⟨rfl, rfl⟩
    cases n with
    | ofNat n => exact nat_runs op n a
    | negSucc n => exact .stop (by omega)

/-- A strict module is initialized and its named function is called once
with one primitive BigInt. All writes affect only uncaptured locals. -/
def ByteTrace (bytes : List UInt8) (entry : String) (n : Int) (xs : List BigInt.Event) : Prop :=
  ∃ m k r, Parses bytes m ∧ entry = m.name ∧ Runs m.op n m.seed k r ∧
    xs = [.initialized, .resolved entry, .normal r]

theorem byte_trace {bytes m} (p : Parses bytes m) (n : Int) (xs : List BigInt.Event) :
    ByteTrace bytes m.name n xs ↔
      xs = [.initialized, .resolved m.name, .normal (reduce m.op n.toNat m.seed)] := by
  constructor
  · rintro ⟨other, k, r, parsed, _, run, trace⟩
    obtain rfl := parsed.unique p
    obtain ⟨rfl, rfl⟩ := runs_iff.mp run
    exact trace
  · exact fun h => ⟨_, _, _, p, rfl, runs_iff.mpr ⟨rfl, rfl⟩, h⟩

private def binOp : BigInt.Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

private def test (x : String) : Expr := .bin .gt (.read x) (.lit (.bigint 0))

private def writeRead (x : String) (value : Expr) (result : String) : Stmt :=
  .seq (.assign x value) (.evaluate (.read result))

private def decreaseByOne (x : String) : Decrement → Expr
  | .subtract => .bin .sub (.read x) (.lit (.bigint 1))
  | _ => .unary .dec (.read x)

private def decreaseResult (x : String) : Decrement → String
  | .postfix => "#0"
  | _ => x

private def changeCounter (x : String) (dec : Decrement) : Stmt :=
  writeRead x (decreaseByOne x dec) (decreaseResult x dec)

private def save (x : String) : Stmt :=
  .declare "#0" false (.unary .numeric (.read x))

private def lowerDec (x : String) (dec : Decrement) : Stmt :=
  match dec with
  | .postfix => .seq (save x) (changeCounter x dec)
  | _ => changeCounter x dec

private def operation (m : Program) : Expr :=
  .bin (binOp m.op) (.read m.acc) (.read m.counter)

private def body (m : Program) : Stmt :=
  .seq (writeRead m.acc (operation m) m.acc) (lowerDec m.counter m.dec)

private def loop (m : Program) : Stmt :=
  .seq (.whileDo (test m.counter) (body m)) (.ret (.read m.acc))

/-- All compiler-generated reads are present, including the result of a
discarded assignment and the saved old value of a postfix decrement. -/
def target (m : Program) (args : List Value) : Stmt :=
  .seq (.declare m.counter true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare m.acc true (.lit (.bigint m.seed))) (loop m))

private structure Distinct (m : Program) : Prop where
  tempCounter : "#0" ≠ m.counter
  tempAcc : "#0" ≠ m.acc
  pair : m.counter ≠ m.acc

private theorem distinct {bytes m} (h : Parses bytes m) : Distinct m := by
  cases h with
  | loop _ hd _ _ _ _ =>
    simp at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩

private def env (m : Program) (n a : Int) : Env :=
  .bind m.counter true (some (.bigint n))
    (.bind m.acc true (some (.bigint a)) (.scope .empty))

private def inner (m : Program) (dec : Decrement) (n a : Int) (saved : Option Value) : Env :=
  match dec with
  | .postfix => .bind "#0" false saved (.scope (env m n a))
  | _ => .scope (env m n a)

private def afterLoop (m : Program) : Kont := .next (.ret (.read m.acc)) (.scope .halt)

private def atGuard (m : Program) (n a : Int) : State :=
  .guard (env m n a) (test m.counter) (body m) none (afterLoop m)

private def again (m : Program) : Kont :=
  .iteration (test m.counter) (body m) none (afterLoop m)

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

private theorem written {e next : Env} {x y : String} {value : Expr} {v result : Value}
    (k : Kont) (eval : value.eval e = .ok v) (write : e.write x v = .ok next)
    (read : next.read y = .ok result) :
    machine.run 4 (.exec e (writeRead x value y) k) = ([], .unwind next .normal k) := by
  let cont := Kont.next (.evaluate (.read y)) k
  have assign : machine.step (.exec e (.assign x value) cont) =
      some ([], match (do e.write x (← value.eval e)) with
        | .ok new => .unwind new .normal cont
        | .error f => .unwind e (.thrown f) cont) := rfl
  have discard : machine.step (.exec next (.evaluate (.read y)) k) =
      some ([], match next.read y with
        | .ok _ => .unwind next .normal k
        | .error f => .unwind next (.thrown f) k) := rfl
  change machine.run 3 (.exec e (.assign x value) cont) = _
  rw [Machine.run, assign, eval]
  simp only [bind, Except.bind, write]
  change machine.run 1 (.exec next (.evaluate (.read y)) k) = _
  rw [Machine.run, discard, read]
  rfl

private theorem arrive {m : Program} (d : Distinct m) (n : Int) :
    (start (target m [.bigint n])).map (machine.run 8) = some ([], atGuard m n m.seed) := by
  have valid (args) : (target m args).valid false = true := by
    have check : (target m args).valid false = (decide [m.counter, m.acc].Nodup && true && true) := by
      cases m with
      | mk _ _ _ _ _ dec => cases dec <;> rfl
    simp [check, d.pair]
  let first := Expr.lit (.bigint n)
  let second := Expr.lit (.bigint m.seed)
  let rest := Stmt.seq (.declare m.acc true second) (loop m)
  let cells : Env := Env.bind m.acc true none (.scope .empty)
  let uninitialized := Env.bind m.counter true none cells
  let half : Env := Env.bind m.counter true (some (.bigint n)) cells
  have p : uninitialized.init m.counter (.bigint n) = .ok half := by
    simp [uninitialized, half, Env.init, Env.update]
  have q : half.init m.acc (.bigint m.seed) = .ok (env m n m.seed) := by
    simp [half, cells, env, Env.init, Env.update, d.pair, Except.map]
  rw [start, if_pos (valid _)]
  change some (machine.run 7 (.exec uninitialized (.declare m.counter true first)
    (.next rest (.scope .halt)))) = _
  rw [Machine.run, initialized (w := true) (value := first) _ rfl p]
  change some (machine.run 4 (.exec half (.declare m.acc true second)
    (.next (loop m) (.scope .halt)))) = _
  rw [Machine.run, initialized (w := true) (value := second) _ rfl q]
  rfl

private theorem guard_step (m : Program) (n a : Int) :
    machine.step (atGuard m n a) = some ([], if 0 < n then
      enter (env m n a) (body m) (again m) else .unwind (env m n a) .normal (afterLoop m)) := by
  have ev : (test m.counter).eval (env m n a) = .ok (.bool (decide (0 < n))) := by
    have read : (env m n a).read m.counter = .ok (.bigint n) := by simp [env, Env.read]
    simp only [test, Expr.eval, read]
    change Except.ok (ε := Fault) (Value.bool (some (decide (0 < n)) == some true)) = _
    cases decide (0 < n) <;> rfl
  simp [machine, atGuard, step, ev, Value.truthy, again]
  split <;> rfl

private theorem exit_loop {m : Program} (d : Distinct m) (n a : Int) (done : n ≤ 0) :
    machine.run 5 (atGuard m n a) = ([.returned (.bigint a)], .done) := by
  let k := Kont.scope .halt
  have ret : machine.step (.exec (env m n a) (.ret (.read m.acc)) k) =
      some ([], match (env m n a).read m.acc with
        | .ok v => .unwind (env m n a) (.returned v) k
        | .error f => .unwind (env m n a) (.thrown f) k) := rfl
  have read : (env m n a).read m.acc = .ok (.bigint a) := by simp [env, Env.read, d.pair]
  rw [Machine.run, guard_step, if_neg (show ¬0 < n by omega)]
  change machine.run 3 (.exec (env m n a) (.ret (.read m.acc)) k) = _
  rw [Machine.run, ret, read]
  rfl

private theorem counter_read {m : Program} (d : Distinct m) (dec : Decrement) (n a saved) :
    (inner m dec n a saved).read m.counter = .ok (.bigint n) := by
  cases dec <;> simp [inner, env, Env.read, d.tempCounter]

private theorem binary_ok {op a n b} (h : BigInt.applyOp op a n = .ok b) :
    binary (binOp op) (.bigint a) (.bigint n) = .ok (.bigint b) := by
  have eq : binary (binOp op) (.bigint a) (.bigint n) =
      (match BigInt.applyOp op a n with
       | .ok z => .ok (.bigint z)
       | .error () => .error .rangeError) := by cases op <;> rfl
  rw [eq, h]

private theorem accumulator_step {m : Program} (d : Distinct m) {n a b : Int}
    (h : BigInt.applyOp m.op a n = .ok b) (k : Kont) :
    machine.run 4 (.exec (inner m m.dec n a none) (writeRead m.acc (operation m) m.acc) k) =
      ([], .unwind (inner m m.dec n b none) .normal k) := by
  have acc : (inner m m.dec n a none).read m.acc = .ok (.bigint a) := by
    cases eq : m.dec <;> simp [inner, env, Env.read, d.tempAcc, d.pair]
  have ev : (operation m).eval (inner m m.dec n a none) = .ok (.bigint b) := by
    simp only [operation, Expr.eval, acc, counter_read d]
    exact binary_ok h
  have write : (inner m m.dec n a none).write m.acc (.bigint b) =
      .ok (inner m m.dec n b none) := by
    cases eq : m.dec <;> simp [inner, env, Env.write, Env.update, Except.map, d.tempAcc, d.pair]
  exact written k ev write (Env.read_write write)

/-- After the optional save, both the assignment and the discarded read
must succeed before leaving the body's lexical scope. -/
private theorem change_counter {m : Program} (d : Distinct m) (dec : Decrement) (n a : Int)
    (k : Kont) :
    machine.run 5 (.exec (inner m dec n a (some (.bigint n)))
      (changeCounter m.counter dec) (.scope k)) =
      ([], .unwind (env m (n - 1) a) .normal k) := by
  let e := inner m dec n a (some (.bigint n))
  let next := inner m dec (n - 1) a (some (.bigint n))
  have ev : (decreaseByOne m.counter dec).eval e = .ok (.bigint (n - 1)) := by
    cases dec <;> simp only [decreaseByOne, e, Expr.eval, counter_read d] <;> rfl
  have write : e.write m.counter (.bigint (n - 1)) = .ok next := by
    cases dec <;> simp [e, next, inner, env, Env.write, Env.update, Except.map, d.tempCounter]
  have read : next.read (decreaseResult m.counter dec) =
      .ok (.bigint (if dec = .postfix then n else n - 1)) := by
    cases dec <;> simp [next, decreaseResult, inner, env, Env.read]
  have drop : machine.run 1 (.unwind next .normal (.scope k)) =
      ([], .unwind (env m (n - 1) a) .normal k) := by cases dec <;> rfl
  exact followed (written (.scope k) ev write read) drop

private def changeSteps : Decrement → Nat
  | .postfix => 8
  | _ => 5

private theorem decrement_step {m : Program} (d : Distinct m) (dec : Decrement) (n a : Int)
    (k : Kont) :
    machine.run (changeSteps dec) (.exec (inner m dec n a none)
      (lowerDec m.counter dec) (.scope k)) =
      ([], .unwind (env m (n - 1) a) .normal k) := by
  cases dec with
  | subtract => exact change_counter d .subtract n a k
  | predec => exact change_counter d .predec n a k
  | «postfix» =>
    let e := inner m .postfix n a none
    let temp := Expr.unary .numeric (.read m.counter)
    have ev : temp.eval e = .ok (.bigint n) := by
      simp only [e, temp, Expr.eval, counter_read d]
      rfl
    have init : e.init "#0" (.bigint n) = .ok (inner m .postfix n a (some (.bigint n))) := rfl
    have saveOld : machine.run 3 (.exec e (lowerDec m.counter .postfix) (.scope k)) =
        ([], .exec (inner m .postfix n a (some (.bigint n)))
          (changeCounter m.counter .postfix) (.scope k)) := by
      change machine.run 2 (.exec e (.declare "#0" false temp)
        (.next (changeCounter m.counter .postfix) (.scope k))) = _
      rw [Machine.run, initialized (w := false) _ ev init]
      rfl
    exact followed saveOld (change_counter d .postfix n a k)

/-- Target transitions per positive iteration. The extra declaration
and sequencing for the postfix result cost three transitions. -/
def Decrement.steps : Decrement → Nat
  | .postfix => 16
  | _ => 13

private theorem iteration {m : Program} (d : Distinct m) {n a b : Int} (pos : 0 < n)
    (update : BigInt.applyOp m.op a n = .ok b) :
    machine.run m.dec.steps (atGuard m n a) = ([], atGuard m (n - 1) b) := by
  let change := lowerDec m.counter m.dec
  let cont := Kont.next change (.scope (again m))
  have entered : enter (env m n a) (body m) (again m) =
      .exec (inner m m.dec n a none) (body m) (.scope (again m)) := by
    cases m with
    | mk _ _ _ _ _ dec => cases dec <;> rfl
  have begin : machine.run 2 (atGuard m n a) =
      ([], .exec (inner m m.dec n a none) (writeRead m.acc (operation m) m.acc) cont) := by
    rw [Machine.run, guard_step, if_pos pos, entered]
    rfl
  have next : machine.run 1 (.unwind (inner m m.dec n b none) .normal cont) =
      ([], .exec (inner m m.dec n b none) change (.scope (again m))) := rfl
  have restart : machine.run 1 (.unwind (env m (n - 1) b) .normal (again m)) =
      ([], atGuard m (n - 1) b) := rfl
  rw [show m.dec.steps = 2 + (4 + (1 + (changeSteps m.dec + 1))) by cases m.dec <;> rfl]
  exact followed begin (followed (accumulator_step d update cont) (followed next
    (followed (decrement_step d m.dec n b (again m)) restart)))

private theorem remaining {m : Program} (d : Distinct m) {n a k r}
    (run : Runs m.op n a k r) :
    machine.run (m.dec.steps * k + 5) (atGuard m n a) = ([.returned (.bigint r)], .done) := by
  induction run with
  | stop done => exact exit_loop d _ _ done
  | @step n a b k r pos update rest ih =>
    rw [Nat.mul_succ, Nat.add_comm (m.dec.steps * k), Nat.add_assoc]
    exact followed (iteration d pos update) ih

/-- Simulation of a source derivation, including the eight entry and
five exit transitions. The bound counts transitions in the local machine,
without charging for the bit complexity of BigInt arithmetic. -/
theorem replay {bytes m n k r} (parsed : Parses bytes m) (run : Runs m.op n m.seed k r) :
    (start (target m [.bigint n])).map (machine.run (13 + m.dec.steps * k)) =
      some ([.returned (.bigint r)], .done) := by
  have d := distinct parsed
  have first := arrive d n
  rw [show 13 + m.dec.steps * k = 8 + (m.dec.steps * k + 5) by omega]
  cases h : start (target m [.bigint n]) with
  | none => simp [h] at first
  | some initial =>
    simp [h] at first
    exact congrArg some (followed first (remaining d run))

theorem local_trace {bytes m} (p : Parses bytes m) (n : Int) (ys : List Local.Event) :
    Local.Observes (target m [.bigint n]) ys ↔
      ys = [.returned (.bigint (reduce m.op n.toNat m.seed))] := by
  have run : Runs m.op n m.seed n.toNat (reduce m.op n.toNat m.seed) :=
    runs_iff.mpr ⟨rfl, rfl⟩
  have obs : Local.Observes (target m [.bigint n])
      [.returned (.bigint (reduce m.op n.toNat m.seed))] :=
    (observes_iff ..).mpr ⟨_, replay p run⟩
  exact ⟨fun h => h.unique obs, fun h => h.symm ▸ obs⟩

def Correct (bytes : List UInt8) (name x y : String) (seed : Nat) (op : BigInt.Op)
    (dec : Decrement) (f : List Value → Stmt) : Prop :=
  let m := Program.mk name x y seed op dec
  (parse bytes = some m ∧ f = target m) ∧ ∀ n : Int,
    (∀ xs, ByteTrace bytes name n xs ↔
      xs = [.initialized, .resolved name, .normal (reduce op n.toNat seed)]) ∧
    (∀ ys, Local.Observes (f [.bigint n]) ys ↔
      ys = [.returned (.bigint (reduce op n.toNat seed))])

theorem certify {bytes name x y seed op dec f}
    (parsed : parse bytes = some ⟨name, x, y, seed, op, dec⟩)
    (generated : f = target ⟨name, x, y, seed, op, dec⟩) :
    Correct bytes name x y seed op dec f := by
  subst f
  have p := parse_iff.mp parsed
  exact ⟨⟨parsed, rfl⟩, fun n => ⟨byte_trace p n, local_trace p n⟩⟩

theorem reduce_mul (n : Nat) (a : Int) :
    reduce .mul n a = a * (Calls.factorial n : Int) := by
  induction n generalizing a with
  | zero => simp [reduce, Calls.factorial]
  | succ n ih => rw [reduce, ih, combine, Calls.factorial, Int.ofNat_mul, Int.mul_assoc]

private def triangle : Nat → Nat
  | 0 => 0
  | n + 1 => n + 1 + triangle n

private theorem triangle_closed (n : Nat) : triangle n = n * (n + 1) / 2 := by
  have twice : 2 * triangle n = n * (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [triangle, Nat.mul_add, ih, Nat.mul_succ (n + 1), Nat.succ_mul n (n + 1)]
      omega
  omega

theorem reduce_add (n : Nat) (a : Int) :
    reduce .add n a = a + (↑(n * (n + 1) / 2 : Nat) : Int) := by
  rw [← triangle_closed]
  induction n generalizing a with
  | zero => simp [reduce, triangle]
  | succ n ih => rw [reduce, ih, combine, triangle, Int.ofNat_add (n + 1), Int.add_assoc]

theorem reduce_sub (n : Nat) (a : Int) :
    reduce .sub n a = a - (↑(n * (n + 1) / 2 : Nat) : Int) := by
  rw [← triangle_closed]
  induction n generalizing a with
  | zero => simp [reduce, triangle]
  | succ n ih =>
    rw [reduce, ih, combine, triangle, Int.ofNat_add (n + 1)]
    omega

namespace Correct

variable {bytes : List UInt8} {name x y : String} {seed : Nat} {op : BigInt.Op}
    {dec : Decrement} {f : List Value → Stmt} (h : Correct bytes name x y seed op dec f)

include h

theorem grammar : Parses bytes ⟨name, x, y, seed, op, dec⟩ := parse_iff.mp h.1.1

theorem call (n r : Int) :
    ByteTrace bytes name n [.initialized, .resolved name, .normal r] ↔
      Local.Observes (f [.bigint n]) [.returned (.bigint r)] := by
  rw [(h.2 n).1, (h.2 n).2]
  simp

theorem replay (n : Int) :
    (start (f [.bigint n])).map (machine.run (13 + dec.steps * n.toNat)) =
      some ([.returned (.bigint (reduce op n.toNat seed))], .done) := by
  rw [h.1.2]
  exact While.replay (n := n) h.grammar (runs_iff.mpr ⟨rfl, rfl⟩)

theorem nonpositive (n : Int) (hn : n ≤ 0) (ys : List Local.Event) :
    Local.Observes (f [.bigint n]) ys ↔ ys = [.returned (.bigint seed)] := by
  rw [(h.2 n).2, show n.toNat = 0 by omega, reduce]

omit h

theorem factorial (p : Correct bytes name x y 1 .mul dec f) (n : Nat) (ys : List Local.Event) :
    Local.Observes (f [.bigint n]) ys ↔ ys = [.returned (.bigint (Calls.factorial n))] := by
  simp [(p.2 n).2, reduce_mul]

/-- The iterative implementation and the recursive factorial program
have the very same complete call observations on all natural inputs. -/
theorem recursive (p : Correct bytes name x y 1 .mul dec f) (n : Nat) (ys : List Local.Event) :
    Local.Observes (f [.bigint n]) ys ↔ Local.Observes (Calls.factorialProgram n) ys := by
  rw [p.factorial, Calls.factorial_exact]

theorem sum (p : Correct bytes name x y 0 .add dec f) (n : Nat) (ys : List Local.Event) :
    Local.Observes (f [.bigint n]) ys ↔
      ys = [.returned (.bigint (↑(n * (n + 1) / 2 : Nat) : Int))] := by
  simp [(p.2 n).2, reduce_add]

end Correct

set_option maxRecDepth 4096 in
example (n : Nat) (ys : List Local.Event) :
    ByteTrace "export function f(i){let p=1n;while(i>0n){p*=i;i--;}return p;}".toUTF8.data.toList
      "f" n [.initialized, .resolved "f", .normal (Calls.factorial n)] ∧
    (Local.Observes (target ⟨"f", "i", "p", 1, .mul, .postfix⟩ [.bigint n]) ys ↔
      Local.Observes (Calls.factorialProgram n) ys) := by
  have h : Correct "export function f(i){let p=1n;while(i>0n){p*=i;i--;}return p;}".toUTF8.data.toList
      "f" "i" "p" 1 .mul .postfix (target ⟨"f", "i", "p", 1, .mul, .postfix⟩) :=
    certify (by decide +kernel) rfl
  exact ⟨(h.call _ _).mpr ((h.factorial n _).mpr rfl), h.recursive n ys⟩

set_option maxRecDepth 4096 in
example : parse ("export function sum(i) { let r=(0n); while ((i) > (0n)) {" ++
    " r = (r + i); --(i); } return (r); }").toUTF8.data.toList =
    some ⟨"sum", "i", "r", 0, .add, .predec⟩ := by decide +kernel

-- A line terminator before a postfix decrement or after return changes
-- how these statements parse, even though the other whitespace is free.
set_option maxRecDepth 4096 in
example : parse "export function f(i){let p=1n;while(i>0n){p*=i;i\n--;}return p;}".toUTF8.data.toList =
    none := by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function f(i){let p=1n;while(i>0n){p*=i;i-=1n;}return\r(p);}".toUTF8.data.toList =
    none := by decide +kernel

end Lemma.Source.Local.While
