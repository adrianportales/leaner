import Lemma.Source.Local.Infix

/-!
Strict exports returning one query about their single parameter. The input
ranges over every Source.Value, including lone UTF-16 surrogates, BigInts,
signed zeros, infinities and the ECMAScript NaN. Objects and symbols lie
outside this model. Number and Boolean intrinsics must be unmodified and
unshadowed when used. The Number predicates never coerce their input.

The source relations below use the exact binary64 value representation
but do not invoke the target operators. A finite magnitude is counted in
units of the smallest positive subnormal, with scale units in one integer.
-/
namespace Lemma.Source.Local.Unary

inductive Op where
  | isNaN | isFinite | isInteger | isSafeInteger
  | typeOf | boolean | neg | doubleNeg | voidOp
  deriving Repr, DecidableEq

open JS.Number in
def Integral : Value → Prop
  | .number (.finite _ m) => scale ∣ units m.val
  | _ => False

open JS.Number in
def SafeInteger : Value → Prop
  | .number (.finite _ m) => scale ∣ units m.val ∧ units m.val < 9007199254740992 * scale
  | _ => False

def Finite : Value → Prop
  | .number (.finite ..) => True
  | _ => False

def Truthy : Value → Prop
  | .null | .undefined | .number .nan => False
  | .number (.infinity _) => True
  | .number (.finite _ m) => m.val ≠ 0
  | .bigint i => i ≠ 0
  | .bool b => b = true
  | .string s => s ≠ []

instance (x : Value) : Decidable (Integral x) := by
  cases x with
  | number n => cases n <;> unfold Integral <;> infer_instance
  | _ => unfold Integral; infer_instance

instance (x : Value) : Decidable (SafeInteger x) := by
  cases x with
  | number n => cases n <;> unfold SafeInteger <;> infer_instance
  | _ => unfold SafeInteger; infer_instance

instance (x : Value) : Decidable (Finite x) := by
  cases x with
  | number n => cases n <;> unfold Finite <;> infer_instance
  | _ => unfold Finite; infer_instance

instance (x : Value) : Decidable (Truthy x) := by
  cases x with
  | number n => cases n <;> unfold Truthy <;> infer_instance
  | _ => unfold Truthy; infer_instance

private theorem scale_pos : 0 < JS.Number.scale := by decide

open JS.Number in
/-- A safe Number is an integer whose magnitude is at most 2^53 - 1.
The characterization is independent of its sign, including at zero. -/
theorem safe_iff (sign : Bool) (m : Fin 0x7ff0000000000000) :
    SafeInteger (.number (.finite sign m)) ↔
      ∃ n : Nat, units m.val = n * scale ∧ n ≤ 9007199254740991 := by
  rw [SafeInteger]
  constructor
  · rintro ⟨⟨n, hn⟩, small⟩
    rw [Nat.mul_comm] at hn
    rw [hn, ← Nat.div_lt_iff_lt_mul scale_pos, Nat.mul_div_cancel _ scale_pos] at small
    exact ⟨n, hn, Nat.le_of_lt_succ small⟩
  · rintro ⟨n, hn, small⟩
    rw [hn]
    exact ⟨Nat.dvd_mul_left _ _, Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le small) scale_pos⟩

/-- ASCII type names represented by their UTF-16 code units. -/
def typeTag (x : Value) : List UInt16 :=
  let label := match x with
    | .undefined => "undefined"
    | .null => "object"
    | .bool _ => "boolean"
    | .bigint _ => "bigint"
    | .number _ => "number"
    | .string _ => "string"
  label.toList.map fun c => c.toNat.toUInt16

def Op.result (op : Op) (x : Value) : Value := match op with
  | .isNaN => .bool (decide (x = .number .nan))
  | .isFinite => .bool (decide (Finite x))
  | .isInteger => .bool (decide (Integral x))
  | .isSafeInteger => .bool (decide (SafeInteger x))
  | .typeOf => .string (typeTag x)
  | .boolean | .doubleNeg => .bool (decide (Truthy x))
  | .neg => .bool (decide (¬ Truthy x))
  | .voidOp => .undefined

def Answers (p : Prop) (r : Value) : Prop :=
  ∃ b : Bool, r = .bool b ∧ (b = true ↔ p)

/-- Independent results of the source forms. Only typeof returns a
String. The void form evaluates its bound reference and returns undefined. -/
def Evaluates (op : Op) (x : Value) : Value → Prop := match op with
  | .isNaN => Answers (x = .number .nan)
  | .isFinite => Answers (Finite x)
  | .isInteger => Answers (Integral x)
  | .isSafeInteger => Answers (SafeInteger x)
  | .typeOf => fun r => r = .string (typeTag x)
  | .boolean | .doubleNeg => Answers (Truthy x)
  | .neg => Answers (¬ Truthy x)
  | .voidOp => fun r => r = .undefined

theorem answers_iff (p : Prop) [Decidable p] (r : Value) :
    Answers p r ↔ r = .bool (decide p) := by
  constructor
  · rintro ⟨b, rfl, answer⟩
    exact congrArg Value.bool (Bool.eq_iff_iff.mpr (answer.trans decide_eq_true_iff.symm))
  · exact fun h => ⟨_, h, decide_eq_true_iff⟩

theorem evaluates_iff (op : Op) (x : Value) (r : Value) :
    Evaluates op x r ↔ r = op.result x := by
  cases op <;> simp only [Evaluates, Op.result, answers_iff]

theorem truthy_iff (x : Value) : Truthy x ↔ x.truthy = true := by
  cases x with
  | number n => cases n <;> simp [Truthy, Value.truthy, JS.Number.isZero, JS.Number.isNaN]
  | _ => simp [Truthy, Value.truthy]

open JS.Number in
theorem integer_iff (n : JS.Number) : Integral (.number n) ↔ n.isInteger = true := by
  cases n <;> simp [Integral, isInteger, Nat.dvd_iff_mod_eq_zero]

open JS.Number in
theorem safe_integer_iff (n : JS.Number) : SafeInteger (.number n) ↔ n.isSafeInteger = true := by
  cases n with
  | nan | infinity => simp [SafeInteger, isInteger, isSafeInteger]
  | finite s m =>
    cases s <;> simp [SafeInteger, isInteger, isSafeInteger, truncInt, signed,
      Nat.dvd_iff_mod_eq_zero, Nat.div_lt_iff_lt_mul scale_pos]

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span fun c => c.isAlphanum || c == '_' || c == '$'
  (String.mk name, rest)

private def header (bytes : List UInt8) : Option (String × String × List Char) := do
  guard (bytes.all (fun b => b < 128))
  let (kw, xs) := word (bytes.map (fun b => Char.ofNat b.toNat))
  guard (kw == "export")
  let (kw, xs) := word xs
  guard (kw == "function")
  let (entry, xs) := word xs
  let '(' :: xs := Infix.trim xs | none
  let (param, xs) := word xs
  let ')' :: xs := Infix.trim xs | none
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "return")
  guard (Infix.validName entry && Infix.validName param)
  -- A line terminator here would end the return statement.
  let xs := xs.dropWhile (fun c => c == ' ' || c == '\t')
  guard (!xs.head?.any (fun c => c == '\r' || c == '\n'))
  return (entry, param, xs)

def Op.available (entry param : String) : Op → Bool
  | .isNaN | .isFinite | .isInteger | .isSafeInteger => entry != "Number" && param != "Number"
  | .boolean => entry != "Boolean" && param != "Boolean"
  | _ => true

inductive Piece where
  | reference
  | query (op : Op)

inductive Form where
  | group
  | bang
  | keyword (op : Op)
  | call (op : Op)

private def numberOp : String → Option Op
  | "isNaN" => some .isNaN
  | "isFinite" => some .isFinite
  | "isInteger" => some .isInteger
  | "isSafeInteger" => some .isSafeInteger
  | _ => none

/-- Each step consumes one formal reference, a grouping parenthesis,
an operator or the complete opening of an allowed intrinsic call. -/
private def head (param : String) : List Char → Option (Option Form × List Char)
  | '(' :: xs => some (some .group, Infix.trim xs)
  | '!' :: xs => some (some .bang, Infix.trim xs)
  | xs => do
    let (name, rest) := word xs
    let tail := Infix.trim rest
    if name = param then return (none, tail)
    match name with
    | "typeof" => return (some (.keyword .typeOf), tail)
    | "void" => return (some (.keyword .voidOp), tail)
    | "Boolean" =>
      let '(' :: xs := tail | none
      return (some (.call .boolean), Infix.trim xs)
    | "Number" =>
      let '.' :: xs := tail | none
      let (method, xs) := word xs
      let op ← numberOp method
      let '(' :: xs := Infix.trim xs | none
      return (some (.call op), Infix.trim xs)
    | _ => none

/-- Grouping preserves the operand. Only negation may take another
query, and only a single negation qualifies as that inner query. -/
private def finish : Form → Piece → List Char → Option (Piece × List Char)
  | .group, p, ')' :: xs => some (p, Infix.trim xs)
  | .bang, .reference, xs => some (.query .neg, xs)
  | .bang, .query .neg, xs => some (.query .doubleNeg, xs)
  | .keyword op, .reference, xs => some (.query op, xs)
  | .call op, .reference, ')' :: xs => some (.query op, Infix.trim xs)
  | _, _, _ => none

private def expression (param : String) : Nat → List Char → Option (Piece × List Char)
  | 0, _ => none
  | k + 1, xs => do
    let (form, rest) ← head param xs
    match form with
    | none => return (.reference, rest)
    | some f =>
      let (p, tail) ← expression param k rest
      finish f p tail

inductive Derives (param : String) : List Char → Piece → List Char → Prop where
  | reference {xs rest} (h : head param xs = some (none, rest)) :
      Derives param xs .reference rest
  | wrap {xs f mid p tail out rest} (outer : head param xs = some (some f, mid))
      (inner : Derives param mid p tail) (closed : finish f p tail = some (out, rest)) :
      Derives param xs out rest

def parse (bytes : List UInt8) : Option (String × String × Op) := do
  let (entry, param, xs) ← header bytes
  let (piece, rest) ← expression param (xs.length + 1) xs
  match piece with
  | .reference => none
  | .query op =>
    if op.available entry param && Infix.complete rest then some (entry, param, op)
    else none

def Parses (bytes : List UInt8) (entry param : String) (op : Op) : Prop :=
  ∃ xs rest, header bytes = some (entry, param, xs) ∧ op.available entry param ∧
    Derives param xs (.query op) rest ∧ Infix.complete rest

private theorem expression_sound {param xs piece rest} (fuel : Nat)
    (h : expression param fuel xs = some (piece, rest)) : Derives param xs piece rest := by
  induction fuel generalizing xs piece rest with
  | zero => contradiction
  | succ k ih =>
    simp only [expression, bind, Option.bind_eq_some] at h
    obtain ⟨⟨form, mid⟩, start, h⟩ := h
    cases form with
    | none =>
      cases h
      exact .reference start
    | some f =>
      simp only [bind, Option.bind_eq_some] at h
      obtain ⟨⟨child, tail⟩, inner, closed⟩ := h
      exact .wrap start (ih inner) closed

theorem parse_sound {bytes entry param op} (h : parse bytes = some (entry, param, op)) :
    Parses bytes entry param op := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨e, p, xs⟩, hh, ⟨piece, rest⟩, he, h⟩ := h
  cases piece with
  | reference => contradiction
  | query q =>
    simp only [ite_eq_right_iff] at h
    split at h
    · rename_i valid
      cases h
      exact ⟨_, _, hh, (Bool.and_eq_true_iff.mp valid).1, expression_sound _ he,
        (Bool.and_eq_true_iff.mp valid).2⟩
    · contradiction

theorem Derives.unique {param xs p q left right}
    (l : Derives param xs p left) (r : Derives param xs q right) : p = q ∧ left = right := by
  induction l generalizing q right with
  | reference h =>
    cases r with
    | reference g =>
      cases Option.some.inj (h.symm.trans g)
      exact ⟨rfl, rfl⟩
    | wrap g _ _ => cases Option.some.inj (h.symm.trans g)
  | wrap h _ done ih =>
    cases r with
    | reference g => cases Option.some.inj (h.symm.trans g)
    | wrap g inner closed =>
      cases Option.some.inj (h.symm.trans g)
      obtain ⟨rfl, rfl⟩ := ih inner
      exact Prod.mk.inj (Option.some.inj (done.symm.trans closed))

theorem Parses.unique {bytes entry x y op other} (left : Parses bytes entry x op)
    (right : Parses bytes entry y other) : x = y ∧ op = other := by
  obtain ⟨_, _, hh, _, p, _⟩ := left
  obtain ⟨_, _, hh', _, q, _⟩ := right
  cases Option.some.inj (hh.symm.trans hh')
  exact ⟨rfl, Piece.query.inj (p.unique q).1⟩

inductive Event where
  | initialized
  | resolved (entry : String)
  | normal (value : Value)
  | visibleWrite (name : String)
  | external (name : String)
  deriving Repr, DecidableEq

/-- One strict call in an ordinary realm. Its result is a primitive
Value, including the original type tag, with no visible side effects. -/
def ByteTrace (bytes : List UInt8) (entry : String) (v : Value) (xs : List Event) : Prop :=
  ∃ param op r, Parses bytes entry param op ∧ Evaluates op v r ∧
    xs = [.initialized, .resolved entry, .normal r]

theorem byte_trace {bytes entry param op} (h : Parses bytes entry param op)
    (v : Value) (xs : List Event) :
    ByteTrace bytes entry v xs ↔ xs = [.initialized, .resolved entry, .normal (op.result v)] := by
  constructor
  · rintro ⟨_, _, r, parsed, evaluated, he⟩
    obtain ⟨_, rfl⟩ := h.unique parsed
    rw [(evaluates_iff ..).mp evaluated] at he
    exact he
  · exact fun eq => ⟨param, op, _, h, (evaluates_iff ..).mpr rfl, eq⟩

def Op.expr (param : String) : Op → Expr
  | .isNaN => .unary .isNaN (.read param)
  | .isFinite => .unary .isFinite (.read param)
  | .isInteger => .unary .isInteger (.read param)
  | .isSafeInteger => .unary .isSafeInteger (.read param)
  | .typeOf => .unary .typeOf (.read param)
  | .boolean => .unary .boolean (.read param)
  | .neg => .negated (.read param)
  | .doubleNeg => .negated (.negated (.read param))
  | .voidOp => .unary .voidOp (.read param)

def target (param : String) (op : Op) (args : List Value) : Stmt :=
  .seq (.declare param true (.lit (args[0]?.getD .undefined))) (.ret (op.expr param))

private def frame (param : String) (v : Value) : Env :=
  .bind param true (some v) (.scope .empty)

private theorem evaluate (param : String) (op : Op) (v : Value) :
    (op.expr param).eval (frame param v) = .ok (op.result v) := by
  have read : (Expr.read param).eval (frame param v) = .ok v := by
    simp [Expr.eval, frame, Env.read]
  cases op with
  | isNaN | isFinite =>
    rw [Op.expr, Expr.eval, read, Op.result]
    cases v with
    | number n => cases n <;> rfl
    | _ => rfl
  | isInteger =>
    rw [Op.expr, Expr.eval, read, Op.result]
    cases v with
    | number n =>
      simp [integer_iff]
      rfl
    | _ => rfl
  | isSafeInteger =>
    rw [Op.expr, Expr.eval, read, Op.result]
    cases v with
    | number n =>
      simp [safe_integer_iff]
      rfl
    | _ => rfl
  | typeOf | voidOp =>
    rw [Op.expr, Expr.eval, read]
    cases v <;> rfl
  | boolean | neg =>
    rw [Op.expr, Expr.eval, read, Op.result]
    simp [truthy_iff]
    rfl
  | doubleNeg =>
    rw [Op.expr, Expr.eval, Expr.eval, read, Op.result]
    simp [truthy_iff]
    change Except.ok (ε := Fault) (Value.bool (!(!v.truthy))) = .ok (.bool v.truthy)
    rw [Bool.not_not]

theorem local_trace (param : String) (op : Op) (v : Value) (ys : List Local.Event) :
    Local.Observes (target param op [v]) ys ↔ ys = [.returned (op.result v)] := by
  have ran : Local.Observes (target param op [v]) [.returned (op.result v)] := by
    apply (observes_iff ..).mpr
    refine ⟨6, ?_⟩
    let initial : Env := Env.bind param true none (.scope .empty)
    let k := Kont.next (.ret (op.expr param)) (.scope .halt)
    have init : initial.init param v = .ok (frame param v) := by
      simp [initial, Env.init, Env.update, frame]
    have startStep : machine.step (.exec initial (.declare param true (.lit v)) k) =
        some ([], match initial.init param v with
          | .ok next => .unwind next .normal k
          | .error f => .unwind initial (.thrown f) k) := rfl
    change some (machine.run 5 (.exec initial (.declare param true (.lit v)) k)) = _
    rw [Machine.run, startStep, init]
    let env := frame param v
    have last : machine.step (.exec env (.ret (op.expr param)) (.scope .halt)) =
        some ([], match (op.expr param).eval env with
          | .ok r => .unwind env (.returned r) (.scope .halt)
          | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
    change some (machine.run 3 (.exec env (.ret (op.expr param)) (.scope .halt))) = _
    rw [Machine.run, last, evaluate]
    rfl
  exact ⟨fun he => he.unique ran, fun he => he.symm ▸ ran⟩

def Correct (bytes : List UInt8) (entry param : String) (op : Op) (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, param, op) ∧ ∀ v : Value,
    (∀ xs, ByteTrace bytes entry v xs ↔
      xs = [.initialized, .resolved entry, .normal (op.result v)]) ∧
    (∀ ys, Local.Observes (f [v]) ys ↔ ys = [.returned (op.result v)])

theorem certify {bytes entry param op} {f : List Value → Stmt}
    (parsed : parse bytes = some (entry, param, op)) (generated : f = target param op) :
    Correct bytes entry param op f := by
  subst f
  exact ⟨parsed, fun v => ⟨byte_trace (parse_sound parsed) v, local_trace param op v⟩⟩

theorem Correct.grammar {bytes entry param op f} (h : Correct bytes entry param op f) :
    Parses bytes entry param op := parse_sound h.1

theorem Correct.call {bytes entry param op f} (h : Correct bytes entry param op f)
    (v r : Value) : ByteTrace bytes entry v [.initialized, .resolved entry, .normal r] ↔
      Local.Observes (f [v]) [.returned r] := by
  rw [(h.2 v).1, (h.2 v).2]
  simp

theorem Correct.returns {bytes entry param op f} (h : Correct bytes entry param op f)
    (v r : Value) : Local.Observes (f [v]) [.returned r] ↔ Evaluates op v r := by
  rw [(h.2 v).2, evaluates_iff]
  simp

/-- Separately certified implementations of Boolean(v) and !!v agree on
every modeled input and on the entire local trace. -/
theorem Correct.double_neg {bytes entry param f other name x g}
    (cast : Correct bytes entry param .boolean f) (negated : Correct other name x .doubleNeg g)
    (v : Value) (ys : List Local.Event) :
    Local.Observes (f [v]) ys ↔ Local.Observes (g [v]) ys := by
  rw [(cast.2 v).2, (negated.2 v).2]
  rfl

open JS.Number in
theorem Correct.safe_integer {bytes entry param f} (h : Correct bytes entry param .isSafeInteger f)
    (sign : Bool) (m : Fin 0x7ff0000000000000) :
    Local.Observes (f [.number (.finite sign m)]) [.returned (.bool true)] ↔
      ∃ n : Nat, units m.val = n * scale ∧ n ≤ 9007199254740991 := by
  rw [h.returns, ← safe_iff sign m]
  simp [Evaluates, Answers]

-- Neither sign of zero is truthy. Both are finite safe integers.
example : Op.isSafeInteger.result (.number .negZero) = .bool true := by decide
example : Op.boolean.result (.number .zero) = .bool false := by decide
example : Op.doubleNeg.result (.number .negZero) = .bool false := by decide
example : Op.neg.result (.number .nan) = .bool true := by decide
example : Op.isNaN.result (.number .nan) = .bool true := by decide
example : Op.isNaN.result .undefined = .bool false := by decide
example : Op.isFinite.result (.bigint 0) = .bool false := by decide
example : Op.isInteger.result (.number .negInf) = .bool false := by decide
example : Op.isInteger.result (.number (.ofBits 1)) = .bool false := by decide
example : Op.isSafeInteger.result (.number (.ofBits 0x433fffffffffffff)) = .bool true := by decide
example : Op.isSafeInteger.result (.number (.ofBits 0xc340000000000000)) = .bool false := by decide
example : Op.boolean.result (.string [0xd800]) = .bool true := by decide
example : Op.typeOf.result .null = .string [111, 98, 106, 101, 99, 116] := by decide
example : Op.voidOp.result (.string [0]) = .undefined := by decide

set_option maxRecDepth 4096 in
example : Correct "export function safe(x){return (Number.isSafeInteger((x)));}".toUTF8.data.toList
    "safe" "x" .isSafeInteger (fun args =>
      .seq (.declare "x" true (.lit (args[0]?.getD .undefined)))
        (.ret (.unary .isSafeInteger (.read "x")))) :=
  certify (by decide) rfl

set_option maxRecDepth 4096 in
example : parse "export function f(x){return !(!x);}".toUTF8.data.toList =
    some ("f", "x", .doubleNeg) := by decide

set_option maxRecDepth 4096 in
example : parse "export function f(Number){return Number.isNaN(Number);}".toUTF8.data.toList =
    none := by decide

example : parse "export function Boolean(x){return Boolean(x);}".toUTF8.data.toList = none := by decide
example : parse "export function f(x){return typeofx;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x){return !y;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x){return\r\nvoid x;}".toUTF8.data.toList = none := by decide

end Lemma.Source.Local.Unary
