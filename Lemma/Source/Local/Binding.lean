import Lemma.Source.Local.Infix

/-!
Strict two-parameter BigInt exports with one lexical constant. Both expressions
use the same precedence grammar as Infix. The initializer can read either
parameter. The return expression can also read the initialized constant.
-/
namespace Lemma.Source.Local.Binding

/-- The type index excludes references to an uninitialized constant.
Other BigInt programs that read a cell in its temporal dead zone require
a ReferenceError semantics and are outside this fragment. -/
inductive Term : Bool → Type where
  | first {ready} : Term ready
  | second {ready} : Term ready
  | bound : Term true
  | lit {ready} (v : Int) : Term ready
  | binary {ready} (op : BigInt.Op) (left right : Term ready) : Term ready
  deriving Repr, DecidableEq

private def nameChar (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span nameChar
  (String.mk name, rest)

/-- Read maximal words, including the four binding names. The strict
binding restrictions apply to parameters and local declarations too. -/
private def header (bytes : List UInt8) :
    Option (String × String × String × String × List Char) := do
  guard (bytes.all (fun b => b < 128))
  let (kw, xs) := word (bytes.map (fun b => Char.ofNat b.toNat))
  guard (kw == "export")
  let (kw, xs) := word xs
  guard (kw == "function")
  let (entry, xs) := word xs
  let '(' :: xs := Infix.trim xs | none
  let (x, xs) := word xs
  let ',' :: xs := Infix.trim xs | none
  let (y, xs) := word xs
  let ')' :: xs := Infix.trim xs | none
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "const")
  let (z, xs) := word xs
  guard ([entry, x, y, z].all Infix.validName)
  let '=' :: xs := Infix.trim xs | none
  return (entry, x, y, z, Infix.trim xs)

private def afterConst (xs : List Char) : Option (List Char) := do
  let ';' :: rest := xs | none
  let (kw, xs) := word rest
  guard (kw == "return")
  -- Leave line terminators intact to enforce the restricted production.
  return xs.dropWhile (fun c => c == ' ' || c == '\t')

private def resolve (ready : Bool) (x y z name : String) : Option (Term ready) :=
  if name = x then some .first
  else if name = y then some .second
  else match ready with
    | true => if name = z then some .bound else none
    | false => none

private def atom (ready : Bool) (x y z : String) : List Char → Option (Term ready × List Char)
  | '(' :: _ => none
  | xs => do
    match Infix.literal xs with
    | some (n, rest) => return (.lit n, rest)
    | none =>
      let (name, rest) := xs.span nameChar
      let t ← resolve ready x y z (String.mk name)
      return (t, Infix.trim rest)

def grammar (ready : Bool) (x y z : String) : Infix.Grammar (Term ready) :=
  ⟨atom ready x y z, fun _ => rfl, .binary⟩

def parse (bytes : List UInt8) :
    Option (String × String × String × String × Term false × Term true) := do
  let (entry, x, y, z, xs) ← header bytes
  guard ([x, y, z].Nodup)
  let (init, middle) ← (grammar false x y z).expression (xs.length + 1) xs
  let ys ← afterConst middle
  let (body, rest) ← (grammar true x y z).expression (ys.length + 1) ys
  if Infix.complete rest then some (entry, x, y, z, init, body) else none

/-- An exact module derivation accounts for both complete expressions
and all separators and whitespace in the input. -/
def Parses (bytes : List UInt8) (entry x y z : String) (init : Term false) (body : Term true) : Prop :=
  ∃ xs middle ys rest, header bytes = some (entry, x, y, z, xs) ∧ [x, y, z].Nodup ∧
    (grammar false x y z).Derives (some .sum) xs init middle ∧ afterConst middle = some ys ∧
    (grammar true x y z).Derives (some .sum) ys body rest ∧ Infix.complete rest

theorem parse_sound {bytes entry x y z init body}
    (h : parse bytes = some (entry, x, y, z, init, body)) : Parses bytes entry x y z init body := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨e, a, b, c, xs⟩, headerOk, witness, guardOk, ⟨i, mid⟩, hi, ys, middleOk,
    ⟨t, rest⟩, ht, h⟩ := h
  have distinct : [a, b, c].Nodup := by
    by_cases h : [a, b, c].Nodup
    · exact h
    · simp only [guard, h, if_false] at guardOk
      contradiction
  split at h
  · cases h
    exact ⟨_, _, _, _, headerOk, distinct, (grammar ..).expression_sound _ hi,
      middleOk, (grammar ..).expression_sound _ ht, by assumption⟩
  · contradiction

theorem Parses.unique {bytes entry x y z u v w init body i t}
    (left : Parses bytes entry x y z init body) (right : Parses bytes entry u v w i t) :
    x = u ∧ y = v ∧ z = w ∧ init = i ∧ body = t := by
  obtain ⟨xs, mid, ys, rest, hh, _, hi, hm, ht, endT⟩ := left
  obtain ⟨xs', mid', ys', rest', hh', _, hi', hm', ht', endU⟩ := right
  cases Option.some.inj (hh.symm.trans hh')
  have sep : ∀ {ms ys}, afterConst ms = some ys → ∃ tail, ms = ';' :: tail := by
    intro ms ys h
    unfold afterConst at h
    split at h
    · exact ⟨_, rfl⟩
    · contradiction
  obtain ⟨_, rfl⟩ := sep hm
  obtain ⟨_, rfl⟩ := sep hm'
  obtain ⟨rfl, rfl⟩ := hi.unique hi'
  obtain rfl := Option.some.inj (hm.symm.trans hm')
  unfold Infix.complete at endT endU
  split at endT
  · split at endU
    · exact ⟨rfl, rfl, rfl, rfl, (ht.unique ht').1⟩
    · contradiction
  · contradiction

/-- Before initialization there is no slot value. A successfully
initialized immutable cell may subsequently be read any number of times. -/
def Slot : Bool → Type
  | false => Unit
  | true => Int

/-- Closing over an immutable BigInt is capture-free. The two formal
references continue to denote the original arguments. -/
def Term.close : {ready : Bool} → Term ready → Slot ready → BigInt.Term
  | _, .first, _ => .first
  | _, .second, _ => .second
  | true, .bound, v => .lit v
  | _, .lit v, _ => .lit v
  | _, .binary op l r, v => .binary op (l.close v) (r.close v)

def eval (a : BigInt.Args) (init : Term false) (body : Term true) : Except Unit Int := do
  let value ← (init.close ()).eval a
  (body.close value).eval a

/-- Evaluate the initializer once, even when the constant is unused.
An abrupt completion stops the call. After a successful silent binding,
the remaining trace is that of the strict BigInt return machine. -/
inductive Executes (entry : String) (a : BigInt.Args) (init : Term false) (body : Term true) :
    List BigInt.Event → Prop where
  | abrupt (failed : (init.close ()).eval a = .error ()) :
      Executes entry a init body [.initialized, .resolved entry, .rangeError]
  | bound {v xs} (ready : (init.close ()).eval a = .ok v)
      (rest : BigInt.Observes ⟨entry, .ret (body.close v)⟩ a xs) :
      Executes entry a init body xs

theorem trace_iff (entry : String) (a : BigInt.Args) (init : Term false)
    (body : Term true) (xs : List BigInt.Event) : Executes entry a init body xs ↔
    xs = [.initialized, .resolved entry, BigInt.outcome (eval a init body)] := by
  constructor
  · intro h
    cases h with
    | abrupt failed => rw [eval, failed]; rfl
    | bound ready rest =>
      rw [eval, ready]
      exact (BigInt.trace_iff ..).mp rest
  · rintro rfl
    unfold eval
    cases hi : (init.close ()).eval a with
    | error => exact .abrupt hi
    | ok v => exact .bound hi (BigInt.complete _ _)

def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args)
    (xs : List BigInt.Event) : Prop :=
  ∃ x y z i t, Parses bytes entry x y z i t ∧ Executes entry a i t xs

theorem byte_trace {bytes entry x y z init body} (h : Parses bytes entry x y z init body)
    (a : BigInt.Args) (xs : List BigInt.Event) : ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (eval a init body)] := by
  constructor
  · rintro ⟨_, _, _, i, t, parsed, ran⟩
    obtain ⟨_, _, _, rfl, rfl⟩ := h.unique parsed
    exact (trace_iff ..).mp ran
  · exact fun he => ⟨x, y, z, init, body, h, (trace_iff ..).mpr he⟩

private def operator : BigInt.Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

def Term.expr (x y z : String) : {ready : Bool} → Term ready → Expr
  | _, .first => .read x
  | _, .second => .read y
  | true, .bound => .read z
  | _, .lit v => .lit (.bigint v)
  | _, .binary op l r => .bin (operator op) (l.expr x y z) (r.expr x y z)

/-- The exact emitted syntax includes both argument positions and the
mutability flag of every cell. The constant is a real local declaration. -/
def target (x y z : String) (init : Term false) (body : Term true) (args : List Value) : Stmt :=
  .seq (.declare x true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare y true (.lit (args[1]?.getD .undefined)))
      (.seq (.declare z false (init.expr x y z)) (.ret (body.expr x y z))))

private def cell : {ready : Bool} → Slot ready → Option Value
  | false, _ => none
  | true, v => some (.bigint v)

private def frame (x y z : String) (a : BigInt.Args) {ready : Bool} (v : Slot ready) : Env :=
  .bind x true (some (.bigint a.first))
    (.bind y true (some (.bigint a.second)) (.bind z false (cell v) (.scope .empty)))

private def result : Except Unit Int → Except Fault Value
  | .ok v => .ok (.bigint v)
  | .error () => .error .rangeError

private theorem distinct {x y z : String} (h : [x, y, z].Nodup) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by simpa [and_assoc] using h

/-- Reading the target cell coincides with capture-free substitution in
the source. The target also propagates faults from either operand. -/
private theorem evaluate {x y z : String} (h : [x, y, z].Nodup)
    (a : BigInt.Args) {ready : Bool} (t : Term ready) (v : Slot ready) :
    (t.expr x y z).eval (frame x y z a v) = result ((t.close v).eval a) := by
  obtain ⟨xy, xz, yz⟩ := distinct h
  induction t with
  | first | second | bound | lit =>
    simp [Term.expr, Expr.eval, frame, cell, Env.read, xy, xz, yz, result, Term.close, BigInt.Term.eval]
  | binary op l r hl hr =>
    rw [Term.expr, Expr.eval, hl, hr, Term.close, BigInt.Term.eval]
    cases (l.close v).eval a with
    | error => rfl
    | ok left =>
      cases (r.close v).eval a with
      | error => rfl
      | ok right =>
        change binary _ (.bigint left) (.bigint right) = result (BigInt.applyOp op left right)
        cases op <;> rfl

private theorem declare_step (env : Env) (name : String) (writable : Bool) (e : Expr) (k : Kont) :
    machine.step (.exec env (.declare name writable e) k) =
      some ([], match (do env.init name (← e.eval env)) with
        | .ok next => .unwind next .normal k
        | .error f => .unwind env (.thrown f) k) := rfl

private theorem declare_ok {env next : Env} {x : String} {v : Value} {e : Expr}
    (writable : Bool) (k : Kont) (ev : e.eval env = .ok v) (h : env.init x v = .ok next) :
    machine.step (.exec env (.declare x writable e) k) =
      some ([], .unwind next .normal k) := by
  rw [declare_step, ev]
  change some ([], match env.init x v with
    | .ok new => State.unwind new .normal k
    | .error f => .unwind env (.thrown f) k) = _
  rw [h]

private theorem finish {env : Env} {e : Expr} {r : Except Unit Int} (h : e.eval env = result r) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([bigIntEvent r], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok x => .unwind env (.returned x) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge, h]
  cases r <;> rfl

private theorem bind_steps {x y z : String} (h : [x, y, z].Nodup)
    (a : BigInt.Args) (init : Term false) (body : Term true) :
    machine.run 5 (.exec (frame x y z a (ready := false) ()) (.declare z false (init.expr x y z))
      (.next (.ret (body.expr x y z)) (.scope .halt))) =
        ([bigIntEvent (eval a init body)], .done) := by
  have ev := evaluate h a init ()
  unfold eval
  cases hi : (init.close ()).eval a with
  | error =>
    rw [Machine.run, declare_step, ev, hi]
    rfl
  | ok v =>
    obtain ⟨xy, xz, yz⟩ := distinct h
    have write : (frame x y z a (ready := false) ()).init z (.bigint v) =
        .ok (frame x y z a (ready := true) v) := by
      simp [frame, cell, Env.init, Env.update, Except.map, xz, yz]
    rw [hi] at ev
    rw [Machine.run, declare_ok false _ ev write]
    exact finish (evaluate h a body v)

theorem local_trace {x y z : String} (h : [x, y, z].Nodup) (init : Term false)
    (body : Term true) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (target x y z init body [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (eval a init body)] := by
  have valid : (target x y z init body [.bigint a.first, .bigint a.second]).valid false = true := by
    change (decide ([x, y, z].Nodup) && true && (decide ([y, z].Nodup) && true && true)) = true
    have tail := (List.nodup_cons.mp h).2
    rw [decide_eq_true h, decide_eq_true tail]
    rfl
  have ran : Local.Observes (target x y z init body [.bigint a.first, .bigint a.second])
      [bigIntEvent (eval a init body)] := by
    apply (observes_iff ..).mpr
    refine ⟨12, ?_⟩
    rw [start, if_pos valid]
    let cells : Env := Env.bind y true none (.bind z false none (.scope .empty))
    let initial := Env.bind x true none cells
    let half : Env := Env.bind x true (some (.bigint a.first)) cells
    have first : initial.init x (.bigint a.first) = .ok half := by
      simp [initial, half, Env.init, Env.update]
    have second : half.init y (.bigint a.second) = .ok (frame x y z a (ready := false) ()) := by
      simp [half, cells, frame, cell, Env.init, Env.update, Except.map, (distinct h).1]
    let block := Stmt.seq (.declare z false (init.expr x y z)) (.ret (body.expr x y z))
    let tail := Stmt.seq (.declare y true (.lit (.bigint a.second))) block
    change some (machine.run 11 (.exec initial (.declare x true (.lit (.bigint a.first)))
      (.next tail (.scope .halt)))) = _
    rw [Machine.run, declare_ok (e := .lit _) true _ rfl first]
    change some (machine.run 8 (.exec half (.declare y true (.lit (.bigint a.second)))
      (.next block (.scope .halt)))) = _
    rw [Machine.run, declare_ok (e := .lit _) true _ rfl second]
    exact congrArg some (bind_steps h a init body)
  exact ⟨fun he => he.unique ran, fun he => he.symm ▸ ran⟩

/-- All source and target traces for a single call with two primitive
BigInts, including division or remainder by zero in either expression. -/
def Correct (bytes : List UInt8) (entry x y z : String) (init : Term false) (body : Term true)
    (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, x, y, z, init, body) ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (eval a init body)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (eval a init body)])

theorem certify {bytes entry x y z init body} {f : List Value → Stmt}
    (parsed : parse bytes = some (entry, x, y, z, init, body)) (generated : f = target x y z init body) :
    Correct bytes entry x y z init body f := by
  subst f
  obtain ⟨_, _, _, _, _, names, _⟩ := parse_sound parsed
  exact ⟨parsed, fun a => ⟨byte_trace (parse_sound parsed) a, local_trace names init body a⟩⟩

theorem Correct.grammar {bytes entry x y z init body f}
    (h : Correct bytes entry x y z init body f) :
    Parses bytes entry x y z init body := parse_sound h.1

theorem Correct.call {bytes entry x y z init body f}
    (h : Correct bytes entry x y z init body f) (a : BigInt.Args) (r : Except Unit Int) :
    ByteTrace bytes entry a [.initialized, .resolved entry, BigInt.outcome r] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases r <;> cases eval a init body <;> simp [BigInt.outcome, bigIntEvent]

-- The constant may be read repeatedly alongside the original parameters.
set_option maxRecDepth 4096 in
example : parse "export function f(a,aa){const n = a*aa;return n+(n-a)%aa;}".toUTF8.data.toList =
    some ("f", "a", "aa", "n", .binary .mul .first .second,
      .binary .add .bound (.binary .rem (.binary .sub .bound .first) .second)) := by decide

private def unused := target "a" "b" "c" (.binary .div .first (.lit 0)) .second

set_option maxRecDepth 4096 in
private theorem unused_checked :
    Correct "export function f(a,b){const c=a/0n;return b;}".toUTF8.data.toList
      "f" "a" "b" "c" (.binary .div .first (.lit 0)) .second unused :=
  certify (by decide) rfl

example (x y : Int) (ys : List Local.Event) :
    Local.Observes (unused [.bigint x, .bigint y]) ys ↔ ys = [.threw .rangeError] :=
  (unused_checked.2 ⟨x, y⟩).2 ys

example : parse "export function f(a,b){const c=c;return a;}".toUTF8.data.toList = none := by decide
example : parse "export function f(a,b){const a=b;return a;}".toUTF8.data.toList = none := by decide
example : parse "export function f(a,b){const c=b;return\na;}".toUTF8.data.toList = none := by decide

end Lemma.Source.Local.Binding
