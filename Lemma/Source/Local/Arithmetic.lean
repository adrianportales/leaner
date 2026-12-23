import Lemma.Source.Local.Infix
import Lemma.Theorems.Number

/-!
Arithmetic over the six primitive value constructors in this model.
A strict export has one or two simple parameters and a single return.
Identifiers are bound in the source reader. Decimal Number literals
are converted from exact natural numbers to canonical binary64 words
in Lean. Decimal BigInt literals retain their full integer values.

The precedence grammar supplies the five operator tokens. Their run-time
meaning depends on the evaluated operands. Source and target share the
binary64 operations, BigInt arithmetic, primitive text formatting and
string-to-number conversion. The theorem is relative to those primitives.
-/
namespace Lemma.Source.Local.Arithmetic

/-- The index separates source Number literals (decimal naturals) from
the binary64 words proposed in the compiler's witness. -/
inductive Tree (encoded : Bool) where
  | first
  | second
  | number (n : Nat)
  | bigint (n : Nat)
  | binary (op : BigInt.Op) (left right : Tree encoded)
  deriving DecidableEq, Repr

abbrev SourceTerm := Tree false
abbrev Term := Tree true

def Tree.encode : SourceTerm → Term
  | .first => .first
  | .second => .second
  | .number n => .number (JS.Number.ofNat n).toBits
  | .bigint n => .bigint n
  | .binary op l r => .binary op l.encode r.encode

def Tree.bound {encoded} (y : Option String) : Tree encoded → Bool
  | .second => y.isSome
  | .binary _ l r => l.bound y && r.bound y
  | _ => true

private def namePart (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span namePart
  (String.mk name, rest)

private def parameters (xs : List Char) : Option (String × Option String × List Char) := do
  let (x, xs) := word xs
  guard (Infix.validName x)
  match Infix.trim xs with
  | ')' :: rest => return (x, none, rest)
  | ',' :: xs =>
    let (y, xs) := word xs
    guard (Infix.validName y)
    let ')' :: rest := Infix.trim xs | none
    return (x, some y, rest)
  | _ => none

private def header (bytes : List UInt8) :
    Option (String × String × Option String × List Char) := do
  guard (bytes.all (· < 128))
  let (kw, xs) := word (bytes.map (fun b => Char.ofNat b.toNat))
  guard (kw == "export")
  let (kw, xs) := word xs
  guard (kw == "function")
  let (entry, xs) := word xs
  guard (Infix.validName entry)
  let '(' :: xs := Infix.trim xs | none
  let (x, y, xs) ← parameters xs
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "return")
  return (entry, x, y, xs.dropWhile (fun c => c == ' ' || c == '\t'))

/-- Consume an unsigned decimal integer. A maximal word must be a
parameter, a decimal BigInt, or a complete sequence of decimal digits. -/
def decimal (digits : List Char) : Option Nat := do
  let d :: tail := digits | none
  guard (digits.all Char.isDigit && (d != '0' || tail.isEmpty))
  return digits.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

private def resolve (x : String) (y : Option String) (token : List Char) : Option SourceTerm :=
  if String.mk token == x then some .first
  else if some (String.mk token) == y then some .second
  else match Infix.literal token with
    | some (n, []) => some (.bigint n)
    | _ => do return .number (← decimal token)

private def atom (x : String) (y : Option String) : List Char → Option (SourceTerm × List Char)
  | '(' :: _ => none
  | xs => do
    let t ← resolve x y (xs.takeWhile namePart)
    return (t, Infix.trim (xs.dropWhile namePart))

def grammar (x : String) (y : Option String) : Infix.Grammar SourceTerm :=
  ⟨atom x y, fun _ => rfl, .binary⟩

private theorem decimal_token {x y token n} (h : resolve x y token = some (.number n)) :
    decimal token = some n := by
  unfold resolve at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  simp only [bind, Option.bind_eq_some] at h
  obtain ⟨_, read, h⟩ := h
  cases h
  exact read

/-- A Number leaf consumes a whole word of decimal digits. For example,
the suffix of 1n cannot be discarded. Remaining punctuation must still
fit the enclosing expression and module grammar. -/
theorem number_atom {x y xs n rest} (h : (grammar x y).atom xs = some (.number n, rest)) :
    ∃ digits suffix, xs = digits ++ suffix ∧ decimal digits = some n ∧
      rest = Infix.trim suffix := by
  change atom x y xs = _ at h
  unfold atom at h
  split at h
  · cases h
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨_, token, h⟩ := h
    cases h
    exact ⟨_, _, List.takeWhile_append_dropWhile.symm, decimal_token token, rfl⟩

def parse (bytes : List UInt8) : Option (String × String × Option String × Term) := do
  let (entry, x, y, xs) ← header bytes
  guard (some x ≠ y)
  let (t, rest) ← (grammar x y).expression (xs.length + 1) xs
  if Infix.complete rest && t.bound y then some (entry, x, y, t.encode) else none

/-- A source derivation includes every byte from the header through the
return semicolon and closing brace. No floating-point word occurs here. -/
def Parses (bytes : List UInt8) (entry x : String) (y : Option String) (t : SourceTerm) : Prop :=
  ∃ xs rest, header bytes = some (entry, x, y, xs) ∧ some x ≠ y ∧
    (grammar x y).Derives (some .sum) xs t rest ∧ Infix.complete rest ∧ t.bound y

theorem parse_sound {bytes entry x y t}
    (h : parse bytes = some (entry, x, y, t)) :
    ∃ raw, Parses bytes entry x y raw ∧ raw.encode = t := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨name, u, v, xs⟩, hh, _, valid, ⟨raw, rest⟩, tree, h⟩ := h
  have distinct : some u ≠ v := by
    intro eq
    simp [guard, eq] at valid
  split at h
  · rename_i done
    cases h
    obtain ⟨complete, bound⟩ := Bool.and_eq_true_iff.mp done
    exact ⟨_, ⟨_, _, hh, distinct, (grammar ..).expression_sound _ tree, complete, bound⟩, rfl⟩
  · cases h

theorem Parses.unique {bytes entry x y t u v s} (h : Parses bytes entry x y t)
    (other : Parses bytes entry u v s) : x = u ∧ y = v ∧ t = s := by
  obtain ⟨xs, rest, hx, _, ht, endT, _⟩ := h
  obtain ⟨ys, tail, hy, _, hs, endS, _⟩ := other
  cases Option.some.inj (hx.symm.trans hy)
  unfold Infix.complete at endT endS
  split at endT
  · split at endS
    · exact ⟨rfl, rfl, (ht.unique hs).1⟩
    · cases endS
  · cases endT

/-- The source first applies ToPrimitive, which is identity on all these
values. A string operand makes addition concatenate UTF-16 code units.
For all other cases ToNumeric retains the BigInt/Number distinction. -/
private def numeric : Value → Int ⊕ JS.Number
  | .bigint i => .inl i
  | .number n => .inr n
  | .undefined => .inr .nan
  | .null => .inr .zero
  | .bool b => .inr (if b then .ofNat 1 else .zero)
  | .string s => .inr (StringNumeric.toNumber s)

def numberOp : BigInt.Op → JS.Number → JS.Number → JS.Number
  | .add => JS.Number.add
  | .sub => JS.Number.sub
  | .mul => JS.Number.mul
  | .div => JS.Number.div
  | .rem => JS.Number.rem

private def numericOp (op : BigInt.Op) (l r : Value) : Except Fault Value :=
  match numeric l, numeric r with
  | .inl i, .inl j =>
    match BigInt.applyOp op i j with
    | .ok z => .ok (.bigint z)
    | .error () => .error .rangeError
  | .inr x, .inr y => .ok (.number (numberOp op x y))
  | _, _ => .error .typeError

def applyOp (op : BigInt.Op) (l r : Value) : Except Fault Value :=
  match op, l, r with
  | .add, .string s, v => .ok (.string (s ++ v.text))
  | .add, v, .string s => .ok (.string (v.text ++ s))
  | _, _, _ => numericOp op l r

private def operator : BigInt.Op → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .rem => .rem

theorem operator_agrees (op : BigInt.Op) (l r : Value) :
    binary (operator op) l r = applyOp op l r := by
  cases op <;> cases l <;> cases r <;> rfl

/-- A successful witness fixes the entire word of each Number literal.
The decoded value equals conversion of the decimal integer in the source. -/
theorem number_literal {n bits : Nat}
    (h : Tree.encode (.number n) = .number bits) :
    bits = (JS.Number.ofNat n).toBits ∧ JS.Number.ofBits bits = JS.Number.ofNat n := by
  rw [Tree.encode] at h
  cases h
  exact ⟨rfl, JS.Number.ofBits_toBits _⟩

theorem Tree.bound_encode (t : SourceTerm) (y : Option String) :
    t.encode.bound y = t.bound y := by
  induction t <;> simp_all only [Tree.encode, Tree.bound]

def Tree.eval (args : List Value) : Term → Except Fault Value
  | .first => .ok (args[0]?.getD .undefined)
  | .second => .ok (args[1]?.getD .undefined)
  | .number bits => .ok (.number (.ofBits bits))
  | .bigint n => .ok (.bigint n)
  | .binary op l r => do
    let x ← l.eval args
    let y ← r.eval args
    applyOp op x y

/-- A source evaluation always starts with the left operand. Its abrupt
completion needs no derivation for the right. When both have completed,
the operator itself can still raise TypeError or RangeError. -/
inductive Evaluates (args : List Value) : SourceTerm → Except Fault Value → Prop where
  | first : Evaluates args .first (.ok (args[0]?.getD .undefined))
  | second : Evaluates args .second (.ok (args[1]?.getD .undefined))
  | number (n) : Evaluates args (.number n) (.ok (.number (.ofNat n)))
  | bigint (n) : Evaluates args (.bigint n) (.ok (.bigint n))
  | leftFailed {op l r f} (left : Evaluates args l (.error f)) :
      Evaluates args (.binary op l r) (.error f)
  | rightFailed {op l r x f} (left : Evaluates args l (.ok x)) (right : Evaluates args r (.error f)) :
      Evaluates args (.binary op l r) (.error f)
  | binary {op l r x y} (left : Evaluates args l (.ok x)) (right : Evaluates args r (.ok y)) :
      Evaluates args (.binary op l r) (applyOp op x y)

theorem Tree.evaluates (args : List Value) (raw : SourceTerm) :
    Evaluates args raw (raw.encode.eval args) := by
  induction raw with
  | first => exact .first
  | second => exact .second
  | number n =>
    rw [Tree.encode, Tree.eval, JS.Number.ofBits_toBits]
    exact .number n
  | bigint n => exact .bigint n
  | binary op l r il ir =>
    rw [Tree.encode, Tree.eval]
    cases hl : l.encode.eval args <;> rw [hl] at il
    · exact .leftFailed il
    · cases hr : r.encode.eval args <;> rw [hr] at ir
      · exact .rightFailed il ir
      · exact .binary il ir

theorem Evaluates.result {args raw r} (h : Evaluates args raw r) :
    raw.encode.eval args = r := by
  induction h with
  | first | second | bigint => rfl
  | number => simp [Tree.encode, Tree.eval]
  | leftFailed _ il => rw [Tree.encode, Tree.eval, il]; rfl
  | rightFailed _ _ il ir | binary _ _ il ir => rw [Tree.encode, Tree.eval, il, ir]; rfl

inductive Event where
  | initialized
  | resolved (name : String)
  | normal (value : Value)
  | abrupt (fault : Fault)
  | visibleWrite (name : String)
  | external (name : String)
  deriving DecidableEq, Repr

def outcome : Except Fault Value → Event
  | .ok v => .normal v
  | .error f => .abrupt f

def event : Except Fault Value → Local.Event
  | .ok v => .returned v
  | .error f => .threw f

/-- The arguments supplied at the call boundary have already been
evaluated. Missing parameters receive undefined and extras are ignored. -/
def ByteTrace (bytes : List UInt8) (entry : String) (args : List Value) (xs : List Event) : Prop :=
  ∃ x y raw r, Parses bytes entry x y raw ∧ Evaluates args raw r ∧
    xs = [.initialized, .resolved entry, outcome r]

theorem byte_trace {bytes entry x y raw} (h : Parses bytes entry x y raw)
    (args : List Value) (xs : List Event) :
    ByteTrace bytes entry args xs ↔
      xs = [.initialized, .resolved entry, outcome (raw.encode.eval args)] := by
  constructor
  · rintro ⟨_, _, _, _, parsed, ev, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := parsed.unique h
    rw [ev.result]
  · exact fun hx => ⟨_, _, _, _, h, raw.evaluates args, hx⟩

def Tree.expr (x : String) (y : Option String) : Term → Expr
  | .first => .read x
  | .second => match y with
    | none => .lit .undefined
    | some z => .read z
  | .number bits => .lit (.number (.ofBits bits))
  | .bigint n => .lit (.bigint n)
  | .binary op l r => .bin (operator op) (l.expr x y) (r.expr x y)

def target (x : String) (y : Option String) (t : Term) (args : List Value) : Stmt :=
  let body := Stmt.ret (t.expr x y)
  .seq (.declare x true (.lit (args[0]?.getD .undefined))) (match y with
    | none => body
    | some z => .seq (.declare z true (.lit (args[1]?.getD .undefined))) body)

private def frame (x : String) (y : Option String) (args : List Value) : Env :=
  .bind x true (some (args[0]?.getD .undefined)) (match y with
    | none => .scope .empty
    | some z => .bind z true (some (args[1]?.getD .undefined)) (.scope .empty))

private theorem expr_eval {x : String} {y : Option String} {t : Term}
    (distinct : some x ≠ y) (bound : t.bound y) (args : List Value) :
    (t.expr x y).eval (frame x y args) = t.eval args := by
  induction t with
  | first => simp [Tree.expr, Tree.eval, Expr.eval, frame, Env.read]
  | second =>
    cases y with
    | none => cases bound
    | some z =>
      have ne : x ≠ z := fun eq => distinct (congrArg some eq)
      simp [Tree.expr, Tree.eval, Expr.eval, frame, Env.read, ne]
  | number | bigint => rfl
  | binary op l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp bound
    rw [Tree.expr, Expr.eval, Tree.eval, il hl, ir hr]
    cases l.eval args <;> cases r.eval args <;> first | rfl | exact operator_agrees _ _ _

private theorem declare_step {env next : Env} {x : String} {v : Value} (k : Kont)
    (h : env.init x v = .ok next) :
    machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], .unwind next .normal k) := by
  have edge : machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], match env.init x v with
        | .ok new => .unwind new .normal k
        | .error f => .unwind env (.thrown f) k) := rfl
  rw [edge, h]

private theorem return_steps {env : Env} {e : Expr} {r} (ev : e.eval env = r) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([event r], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge, ev]
  cases r <;> rfl

theorem local_trace {x : String} {y : Option String} {t : Term}
    (distinct : some x ≠ y) (bound : t.bound y) (args : List Value) (ys : List Local.Event) :
    Local.Observes (target x y t args) ys ↔ ys = [event (t.eval args)] := by
  have observed : Local.Observes (target x y t args) [event (t.eval args)] := by
    apply (observes_iff ..).mpr
    have ev := expr_eval distinct bound args
    let l := args[0]?.getD .undefined
    let r := args[1]?.getD .undefined
    cases y with
    | none =>
      let initial : Env := Env.bind x true none (.scope .empty)
      have first : initial.init x l = .ok (frame x none args) := by
        simp [initial, frame, Env.init, Env.update, l]
      have ok : (target x none t args).valid false = true := rfl
      refine ⟨6, ?_⟩
      rw [start, if_pos ok]
      change some (machine.run 5 (.exec initial (.declare x true (.lit l))
        (.next (.ret (t.expr x none)) (.scope .halt)))) = _
      rw [Machine.run, declare_step _ first]
      exact congrArg some (return_steps ev)
    | some z =>
      have ne : x ≠ z := fun eq => distinct (congrArg some eq)
      have ok : (target x (some z) t args).valid false = true := by
        change (decide ([x, z].Nodup) && true && true) = true
        simp [ne]
      let initial : Env := Env.bind x true none (.bind z true none (.scope .empty))
      let half : Env := Env.bind x true (some l) (.bind z true none (.scope .empty))
      have first : initial.init x l = .ok half := by
        simp [initial, half, Env.init, Env.update]
      have second : half.init z r = .ok (frame x (some z) args) := by
        simp [half, frame, Env.init, Env.update, Except.map, ne, l, r]
      refine ⟨9, ?_⟩
      rw [start, if_pos ok]
      let rest := Stmt.seq (.declare z true (.lit r)) (.ret (t.expr x (some z)))
      change some (machine.run 8 (.exec initial (.declare x true (.lit l))
        (.next rest (.scope .halt)))) = _
      rw [Machine.run, declare_step _ first]
      change some (machine.run 5 (.exec half (.declare z true (.lit r))
        (.next (.ret (t.expr x (some z))) (.scope .halt)))) = _
      rw [Machine.run, declare_step _ second]
      exact congrArg some (return_steps ev)
  exact ⟨fun he => he.unique observed, fun he => he.symm ▸ observed⟩

def Correct (bytes : List UInt8) (entry x : String) (y : Option String) (t : Term)
    (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, x, y, t) ∧ ∀ args : List Value,
    (∀ xs, ByteTrace bytes entry args xs ↔
      xs = [.initialized, .resolved entry, outcome (t.eval args)]) ∧
    (∀ ys, Local.Observes (f args) ys ↔ ys = [event (t.eval args)])

theorem certify {bytes entry x y t f} (parsed : parse bytes = some (entry, x, y, t))
    (generated : f = target x y t) : Correct bytes entry x y t f := by
  subst f
  obtain ⟨raw, h, rfl⟩ := parse_sound parsed
  have source := byte_trace h
  obtain ⟨_, _, _, distinct, _, _, bound⟩ := h
  have well : raw.encode.bound y := by rw [Tree.bound_encode]; exact bound
  exact ⟨parsed, fun args => ⟨source args, local_trace distinct well args⟩⟩

theorem Correct.grammar {bytes entry x y t f} (h : Correct bytes entry x y t f) :
    ∃ raw, Parses bytes entry x y raw ∧ raw.encode = t :=
  parse_sound h.1

theorem Correct.call {bytes entry x y t f} (h : Correct bytes entry x y t f)
    (args : List Value) (r : Except Fault Value) :
    ByteTrace bytes entry args [.initialized, .resolved entry, outcome r] ↔
      Local.Observes (f args) [event r] := by
  rw [(h.2 args).1, (h.2 args).2]
  cases r <;> cases t.eval args <;> simp [outcome, event]

theorem Correct.add {bytes entry x y f}
    (h : Correct bytes entry x (some y) (.binary .add .first .second) f)
    (l r : Value) (ys : List Local.Event) :
    Local.Observes (f [l, r]) ys ↔ ys = [event (applyOp .add l r)] :=
  (h.2 [l, r]).2 ys

theorem Correct.concat_left {bytes entry x y f}
    (h : Correct bytes entry x (some y) (.binary .add .first .second) f)
    (s : List UInt16) (v : Value) (ys : List Local.Event) :
    Local.Observes (f [.string s, v]) ys ↔ ys = [.returned (.string (s ++ v.text))] := by
  rw [h.add]
  cases v <;> rfl

theorem Correct.concat_right {bytes entry x y f}
    (h : Correct bytes entry x (some y) (.binary .add .first .second) f)
    (v : Value) (s : List UInt16) (ys : List Local.Event) :
    Local.Observes (f [v, .string s]) ys ↔ ys = [.returned (.string (v.text ++ s))] := by
  rw [h.add]
  cases v <;> rfl

theorem Correct.mixed {bytes entry x y op f}
    (h : Correct bytes entry x (some y) (.binary op .first .second) f)
    (n : JS.Number) (i : Int) (ys : List Local.Event) :
    (Local.Observes (f [.number n, .bigint i]) ys ↔ ys = [.threw .typeError]) ∧
    (Local.Observes (f [.bigint i, .number n]) ys ↔ ys = [.threw .typeError]) := by
  rw [(h.2 _).2, (h.2 _).2]
  cases op <;> exact ⟨Iff.rfl, Iff.rfl⟩

theorem Correct.difference {bytes entry x f}
    (h : Correct bytes entry x none
      (.binary .sub (.binary .add .first (.number 0x4000000000000000)) .first) f)
    (n : JS.Number) (ys : List Local.Event) :
    Local.Observes (f [.number n]) ys ↔
      ys = [.returned (.number ((n.add (.ofNat 2)).sub n))] :=
  (h.2 [.number n]).2 ys

theorem Correct.numbers {bytes entry x y op f}
    (h : Correct bytes entry x (some y) (.binary op .first .second) f)
    (l r : JS.Number) (ys : List Local.Event) :
    Local.Observes (f [.number l, .number r]) ys ↔ ys = [.returned (.number (numberOp op l r))] := by
  rw [(h.2 _).2]
  cases op <;> rfl

theorem Correct.bigints {bytes entry x y op f}
    (h : Correct bytes entry x (some y) (.binary op .first .second) f)
    (l r : Int) (ys : List Local.Event) :
    Local.Observes (f [.bigint l, .bigint r]) ys ↔ ys = [bigIntEvent (BigInt.applyOp op l r)] := by
  rw [(h.2 _).2]
  have same (x : Except Unit Int) :
      event (match x with
        | .ok i => .ok (.bigint i)
        | .error () => .error .rangeError) = bigIntEvent x := by cases x <;> rfl
  rw [← same]
  cases op <;> rfl

/-- The finite hypothesis is necessary for cancellation of x - x. -/
theorem Correct.sub_self {bytes entry x f}
    (h : Correct bytes entry x none (.binary .sub .first .first) f)
    (n : JS.Number) (finite : n.isFinite) (ys : List Local.Event) :
    Local.Observes (f [.number n]) ys ↔ ys = [.returned (.number .zero)] := by
  rw [← JS.Number.sub_self n finite]
  exact (h.2 [.number n]).2 ys

private def allowed : Except Fault Value → Prop
  | .ok _ => True
  | .error f => f = .typeError ∨ f = .rangeError

private theorem op_allowed (op : BigInt.Op) (x y : Value) : allowed (applyOp op x y) := by
  unfold applyOp
  split
  · exact True.intro
  · exact True.intro
  · unfold numericOp
    split
    · split
      · exact True.intro
      · exact Or.inr rfl
    · exact True.intro
    · exact Or.inl rfl

private theorem eval_allowed (args : List Value) (t : Term) : allowed (t.eval args) := by
  induction t with
  | first | second | number | bigint => exact True.intro
  | binary op l r il ir =>
    rw [Tree.eval]
    cases hl : l.eval args <;> rw [hl] at il
    · exact il
    · cases hr : r.eval args <;> rw [hr] at ir
      · exact ir
      · exact op_allowed _ _ _

/-- Name resolution and the argument protocol exclude reference errors,
including calls with missing arguments. -/
theorem Correct.fault {bytes entry x y t f args kind} (h : Correct bytes entry x y t f)
    (observed : Local.Observes (f args) [.threw kind]) :
    kind = .typeError ∨ kind = .rangeError := by
  have eq := (List.cons.inj (((h.2 args).2 _).mp observed)).1
  have valid := eval_allowed args t
  cases e : t.eval args <;> rw [e] at eq valid
  · cases eq
    exact valid
  · cases eq

private def delta : Term := .binary .sub (.binary .add .first (.number 0x4000000000000000)) .first

set_option maxRecDepth 4096 in
private theorem checked_delta :
    Correct "export function difference(x){return (x + 2) - x;}".toUTF8.data.toList
      "difference" "x" none delta (target "x" none delta) :=
  certify (by decide +kernel) rfl

-- Even a safe input can have an intermediate sum beyond the safe range.
example : Local.Observes (target "x" none delta [.number (.ofNat 9007199254740991)])
    [.returned (.number (.ofNat 1))] :=
  (checked_delta.difference _ _).mpr rfl

example : Local.Observes (target "x" none delta [.number (.ofNat 18014398509481984)])
    [.returned (.number .zero)] :=
  (checked_delta.difference _ _).mpr rfl

set_option maxRecDepth 4096 in
example : parse "export function rounded(x){return 9007199254740993;}".toUTF8.data.toList =
    some ("rounded", "x", none, .number 0x4340000000000000) := by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function f(x){return x+01;}".toUTF8.data.toList = none := by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function f(x){return\n(x+2);}".toUTF8.data.toList = none := by decide +kernel

-- The first operation throws before the mixed Number/BigInt subtraction.
private def faults : Term :=
  .binary .add (.binary .div .first (.bigint 0))
    (.binary .sub .second (.number 0x3ff0000000000000))

set_option maxRecDepth 4096 in
private theorem checked_faults :
    Correct "export function f(x,y){return (x/0n)+(y-1);}".toUTF8.data.toList
      "f" "x" (some "y") faults (target "x" (some "y") faults) :=
  certify (by decide +kernel) rfl

example (x y : Int) : Local.Observes (target "x" (some "y") faults [.bigint x, .bigint y])
    [.threw .rangeError] :=
  ((checked_faults.2 [.bigint x, .bigint y]).2 _).mpr rfl

end Lemma.Source.Local.Arithmetic
