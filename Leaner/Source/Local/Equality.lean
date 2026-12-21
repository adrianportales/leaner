import Leaner.Source.Local.Infix

/-!
Equality for strict, two-parameter, single-return ECMAScript modules.
The call protocol fixes an ordinary realm with unmodified intrinsics.
For Object.is the module and its parameters cannot shadow Object.

All pairs of modeled primitive values are covered. Strings are sequences
of UTF-16 code units, including lone surrogates. Numbers are ECMAScript
values, so NaN payloads are unobservable, all finite binary64 magnitudes
are canonical, and zeros retain their signs. Symbols and object identities
are outside the Value type. No coercions or user code are involved.
-/
namespace Leaner.Source.Local.Equality

inductive Op where
  | sameValue
  | strictEq
  | strictNe
  deriving Repr, DecidableEq

/-- A nonzero finite Number has a unique magnitude and sign. Only strict
equality ignores the sign of zero. Only SameValue relates NaNs. -/
def NumberEqual (same : Bool) : JS.Number → JS.Number → Prop
  | .nan, .nan => same = true
  | .infinity s, .infinity t => s = t
  | .finite s m, .finite t n => m = n ∧ (s = t ∨ (same = false ∧ m.val = 0))
  | _, _ => False

instance (same : Bool) (x y : JS.Number) : Decidable (NumberEqual same x y) := by
  cases x <;> cases y <;> unfold NumberEqual <;> infer_instance

/-- The source relation compares primitives only within the same type.
Code-unit equality uses neither Unicode normalization nor scalar decoding. -/
def Equal (same : Bool) : Value → Value → Prop
  | .undefined, .undefined | .null, .null => True
  | .bool a, .bool b => a = b
  | .bigint a, .bigint b => a = b
  | .string a, .string b => a = b
  | .number a, .number b => NumberEqual same a b
  | _, _ => False

instance (same : Bool) (x y : Value) : Decidable (Equal same x y) := by
  cases x <;> cases y <;> unfold Equal <;> infer_instance

def Op.Holds : Op → Value → Value → Prop
  | .sameValue => Equal true
  | .strictEq => Equal false
  | .strictNe => fun x y => ¬ Equal false x y

instance (op : Op) (x y : Value) : Decidable (op.Holds x y) := by
  cases op <;> unfold Op.Holds <;> infer_instance

def Op.result (op : Op) (x y : Value) : Bool := decide (op.Holds x y)

private theorem number_same (x y : JS.Number) : NumberEqual true x y ↔ x = y := by
  cases x <;> cases y <;> simp [NumberEqual, and_comm]

private theorem number_strict (x y : JS.Number) :
    NumberEqual false x y ↔ x.strictEq y = true := by
  cases x <;> cases y <;>
    simp [NumberEqual, JS.Number.strictEq, JS.Number.isNaN, JS.Number.isZero, JS.Number.sameValue]
  rename_i s m t n
  by_cases eq : m = n
  · subst n
    simp [or_comm]
  · have ne : ¬(m.val = 0 ∧ n.val = 0) := fun h => eq (Fin.ext (h.1.trans h.2.symm))
    simp [eq, ne]

theorem same_iff (x y : Value) : Op.sameValue.Holds x y ↔ x = y := by
  cases x <;> cases y <;> simp [Op.Holds, Equal, number_same]

theorem strict_iff (x y : Value) : Op.strictEq.Holds x y ↔ x.strictEq y = true := by
  cases x <;> cases y <;> simp [Op.Holds, Equal, number_strict, Value.strictEq]

theorem same_result (x y : Value) : Op.sameValue.result x y = decide (x = y) := by
  simp [Op.result, same_iff]

theorem strict_result (x y : Value) : Op.strictEq.result x y = x.strictEq y := by
  simp [Op.result, strict_iff]

theorem different_result (x y : Value) : Op.strictNe.result x y = !(x.strictEq y) := by
  have h : Op.strictNe.Holds x y ↔ x.strictEq y ≠ true := not_congr (strict_iff x y)
  simp [Op.result, h]

/-- The only SameValue versus strict equality disagreements. -/
def Exceptional (x y : Value) : Prop :=
  (x = .number .nan ∧ y = .number .nan) ∨
  (x = .number .zero ∧ y = .number .negZero) ∨
  (x = .number .negZero ∧ y = .number .zero)

private theorem numbers_differ (x y : JS.Number) :
    decide (NumberEqual true x y) ≠ decide (NumberEqual false x y) ↔
      Exceptional (.number x) (.number y) := by
  cases x <;> cases y <;>
    simp [Exceptional, JS.Number.zero, JS.Number.negZero, NumberEqual]
  rename_i s m t n
  by_cases eq : m = n
  · subst n
    have zero : m.val = 0 ↔ m = 0 := by rw [Fin.ext_iff]; rfl
    cases s <;> cases t <;> simp [zero]
  · have ne : ¬(m = 0 ∧ n = 0) := fun h => eq (h.1.trans h.2.symm)
    cases s <;> cases t <;> simp [eq, ne]

theorem differs_iff (x y : Value) :
    Op.sameValue.result x y ≠ Op.strictEq.result x y ↔ Exceptional x y := by
  cases x <;> cases y <;> first
    | exact numbers_differ _ _
    | simp [Op.result, Op.Holds, Equal, Exceptional]

private def nameChar (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span nameChar
  (String.mk name, rest)

private def header (bytes : List UInt8) : Option (String × String × String × List Char) := do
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
  guard (kw == "return")
  guard ([entry, x, y].all Infix.validName)
  -- A line terminator after return would end the statement immediately.
  let xs := xs.dropWhile (fun c => c == ' ' || c == '\t')
  guard (!xs.head?.any (fun c => c == '\r' || c == '\n'))
  return (entry, x, y, xs)

/-- A reference is exactly the requested identifier, possibly grouped.
A parenthesis consumes one character, so the input length bounds nesting. -/
private def reference (name : String) : Nat → List Char → Option (List Char)
  | 0, _ => none
  | n + 1, '(' :: xs => do
    let ')' :: rest ← reference name n (Infix.trim xs) | none
    return Infix.trim rest
  | _ + 1, xs => do
    let (actual, rest) := word xs
    guard (actual == name)
    return Infix.trim rest

private def operand (name : String) (xs : List Char) :=
  reference name (xs.length + 1) (Infix.trim xs)

private def strict (x y : String) (xs : List Char) : Option (Op × List Char) := do
  let c :: '=' :: '=' :: xs ← operand x xs | none
  guard (c == '=' || c == '!')
  let tail ← operand y xs
  return (if c == '=' then .strictEq else .strictNe, tail)

/-- The only intrinsic call accepted has exactly the two formal references
in declaration order. Strict comparisons read the same two parameters. -/
private def intrinsic (x y : String) (xs : List Char) : Option (Op × List Char) := do
  let (base, xs) := word xs
  guard (base == "Object")
  let '.' :: xs := Infix.trim xs | none
  let (prop, xs) := word xs
  guard (prop == "is")
  let '(' :: xs := Infix.trim xs | none
  let ',' :: xs ← operand x xs | none
  let ')' :: xs ← operand y xs | none
  return (.sameValue, Infix.trim xs)

private def comparison (x y : String) (xs : List Char) :=
  strict x y xs <|> intrinsic x y xs

private def expression (x y : String) : Nat → List Char → Option (Op × List Char)
  | 0 => fun _ => none
  | n + 1 => fun xs => match comparison x y xs with
    | some result => some result
    | none => match xs with
      | '(' :: tail => do
        let (op, ')' :: tail) ← expression x y n (Infix.trim tail) | none
        return (op, Infix.trim tail)
      | _ => none

/-- Temporary names cannot be surface identifiers. Check freshness and
the absence of a shadowing Object binding in the certificate itself. -/
def Safe (entry x y : String) (op : Op) : Prop :=
  [x, y, "#0", "#1"].Nodup ∧ (op = .sameValue → "Object" ∉ [entry, x, y])

instance (entry x y : String) (op : Op) : Decidable (Safe entry x y op) := by
  unfold Safe
  infer_instance

def parse (bytes : List UInt8) : Option (String × String × String × Op) := do
  let (entry, x, y, xs) ← header bytes
  let (op, rest) ← expression x y (xs.length + 1) xs
  if Safe entry x y op ∧ Infix.complete rest then some (entry, x, y, op) else none

inductive Derives (x y : String) : List Char → Op → List Char → Prop where
  | direct {xs op rest} (h : comparison x y xs = some (op, rest)) : Derives x y xs op rest
  | group {xs op rest} (outer : comparison x y ('(' :: xs) = none)
      (h : Derives x y (Infix.trim xs) op (')' :: rest)) :
      Derives x y ('(' :: xs) op (Infix.trim rest)

def Parses (bytes : List UInt8) (entry x y : String) (op : Op) : Prop :=
  ∃ xs rest, header bytes = some (entry, x, y, xs) ∧ Safe entry x y op ∧
    Derives x y xs op rest ∧ Infix.complete rest

private theorem expression_sound {x y xs op rest} (n : Nat)
    (h : expression x y n xs = some (op, rest)) : Derives x y xs op rest := by
  induction n generalizing xs rest with
  | zero => contradiction
  | succ n ih =>
    simp only [expression] at h
    split at h
    · cases h
      exact .direct (by assumption)
    · rename_i outer
      split at h
      · simp only [bind, Option.bind_eq_some] at h
        obtain ⟨⟨v, tail⟩, parsed, h⟩ := h
        split at h
        · cases h
          simp_all only [Prod.mk.injEq, and_self, true_and]
          exact .group outer (ih parsed)
        · contradiction
      · contradiction

theorem parse_sound {bytes entry x y op} (h : parse bytes = some (entry, x, y, op)) :
    Parses bytes entry x y op := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨e, a, b, xs⟩, hh, ⟨o, rest⟩, he, h⟩ := h
  split at h
  · rename_i ok
    cases h
    exact ⟨_, _, hh, ok.1, expression_sound _ he, ok.2⟩
  · contradiction

private theorem Derives.replay {x y xs op rest} (h : Derives x y xs op rest) :
    ∃ k, ∀ n, k ≤ n → expression x y n xs = some (op, rest) := by
  induction h with
  | @direct xs op rest h =>
    refine ⟨1, ?_⟩
    rintro (_ | n) hn
    · contradiction
    simp [expression, h]
  | group outer _ ih =>
    obtain ⟨k, read⟩ := ih
    refine ⟨k + 1, ?_⟩
    rintro (_ | n) hn
    · contradiction
    simp [expression, outer, read n (Nat.le_of_succ_le_succ hn)]

theorem Parses.unique {bytes entry x y op a b other} (left : Parses bytes entry x y op)
    (right : Parses bytes entry a b other) : x = a ∧ y = b ∧ op = other := by
  obtain ⟨xs, rest, hh, _, h, _⟩ := left
  obtain ⟨xs', rest', hh', _, h', _⟩ := right
  cases Option.some.inj (hh.symm.trans hh')
  obtain ⟨k, run⟩ := h.replay
  obtain ⟨n, run'⟩ := h'.replay
  have eq := (run (n+k) (by omega)).symm.trans (run' _ (by omega))
  exact ⟨rfl, rfl, congrArg Prod.fst (Option.some.inj eq)⟩

inductive Evaluates (op : Op) (a b : Value) : Bool → Prop where
  | yes (h : op.Holds a b) : Evaluates op a b true
  | no (h : ¬op.Holds a b) : Evaluates op a b false

theorem evaluates_iff (op : Op) (a b : Value) (r : Bool) :
    Evaluates op a b r ↔ r = op.result a b := by
  constructor
  · intro h
    cases h with
    | yes h | no h => simp [Op.result, h]
  · rintro rfl
    by_cases h : op.Holds a b
    · rw [Op.result, decide_eq_true h]
      exact .yes h
    · rw [Op.result, decide_eq_false h]
      exact .no h

/-- One strict module initialization, export resolution and ordinary
call with two primitive values. The trace type includes possible visible
writes and external events, which these comparisons never issue. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a b : Value) (xs : List Source.Event) : Prop :=
  ∃ x y op r, Parses bytes entry x y op ∧ Evaluates op a b r ∧
    xs = [.initialized, .resolved entry, .normal r]

theorem byte_trace {bytes entry x y op} (h : Parses bytes entry x y op)
    (a b : Value) (xs : List Source.Event) : ByteTrace bytes entry a b xs ↔
      xs = [.initialized, .resolved entry, .normal (op.result a b)] := by
  constructor
  · rintro ⟨_, _, _, r, parsed, evaluated, he⟩
    obtain ⟨_, _, rfl⟩ := h.unique parsed
    rw [(evaluates_iff ..).mp evaluated] at he
    exact he
  · exact fun eq => ⟨x, y, op, _, h, (evaluates_iff ..).mpr rfl, eq⟩

/-- Object.is saves its two argument values in order, before applying
the intrinsic. Strict equality and inequality use no temporary cells. -/
def Op.body (x y : String) : Op → Stmt
  | .sameValue =>
    .seq (.declare "#0" false (.read x))
      (.seq (.declare "#1" false (.read y)) (.ret (.sameValue (.read "#0") (.read "#1"))))
  | .strictEq => .ret (.bin .strictEq (.read x) (.read y))
  | .strictNe => .ret (.negated (.bin .strictEq (.read x) (.read y)))

def target (x y : String) (op : Op) (args : List Value) : Stmt :=
  .seq (.declare x true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare y true (.lit (args[1]?.getD .undefined))) (op.body x y))

private theorem declare_steps {env next : Env} {x : String} {v : Value} {e : Expr}
    (writable : Bool) (n : Nat) (rest : Stmt) (k : Kont)
    (ev : e.eval env = .ok v) (h : env.init x v = .ok next) :
    machine.run (n + 3) (.exec env (.seq (.declare x writable e) rest) k) =
      machine.run n (.exec next rest k) := by
  have edge : machine.step (.exec env (.declare x writable e) (.next rest k)) =
      some ([], match (do env.init x (← e.eval env)) with
        | .ok new => .unwind new .normal (.next rest k)
        | .error f => .unwind env (.thrown f) (.next rest k)) := rfl
  rw [ev] at edge
  change _ = some ([], match env.init x v with
    | .ok new => State.unwind new .normal (.next rest k)
    | .error f => .unwind env (.thrown f) (.next rest k)) at edge
  rw [h] at edge
  change machine.run (n + 2) (.exec env (.declare x writable e) (.next rest k)) = _
  rw [Machine.run, edge]
  rfl

private theorem finish {env : Env} {e : Expr} {r : Bool} (ev : e.eval env = .ok (.bool r)) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([.returned (.bool r)], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge, ev]
  rfl

private theorem fresh {x y : String} (h : [x, y, "#0", "#1"].Nodup) :
    x ≠ y ∧ x ≠ "#0" ∧ x ≠ "#1" ∧ y ≠ "#0" ∧ y ≠ "#1" := by
  simpa [and_assoc] using h

private def params (x y : String) (a b : Value) (tail : Env) : Env :=
  .bind x true (some a) (.bind y true (some b) tail)

private def Op.reserved : Op → Env
  | .sameValue => .bind "#0" false none (.bind "#1" false none (.scope .empty))
  | _ => .scope .empty

private def Op.steps : Op → Nat
  | .sameValue => 9
  | _ => 3

private theorem strict_eval {x y : String} (xy : x ≠ y) (a b : Value) :
    (Expr.bin .strictEq (.read x) (.read y)).eval (params x y a b (.scope .empty)) =
      .ok (.bool (a.strictEq b)) := by
  simp [Expr.eval, params, Env.read, xy]
  rfl

private theorem body_steps {x y : String} (h : [x, y, "#0", "#1"].Nodup)
    (op : Op) (a b : Value) :
    machine.run op.steps (.exec (params x y a b op.reserved) (op.body x y) (.scope .halt)) =
      ([.returned (.bool (op.result a b))], .done) := by
  obtain ⟨xy, x0, x1, y0, y1⟩ := fresh h
  cases op with
  | strictEq =>
    rw [strict_result]
    exact finish (strict_eval xy a b)
  | strictNe =>
    rw [different_result]
    apply finish
    simp only [Op.reserved]
    rw [Expr.eval, strict_eval xy]
    rfl
  | sameValue =>
    let reserved := params x y a b Op.sameValue.reserved
    let first := params x y a b (.bind "#0" false (some a) (.bind "#1" false none (.scope .empty)))
    let both := params x y a b (.bind "#0" false (some a) (.bind "#1" false (some b) (.scope .empty)))
    have rx : (Expr.read x).eval reserved = .ok a := by
      simp [Expr.eval, reserved, params, Env.read]
    have ry : (Expr.read y).eval first = .ok b := by
      simp [Expr.eval, first, params, Env.read, xy]
    have init0 : reserved.init "#0" a = .ok first := by
      simp [reserved, first, params, Op.reserved, Env.init, Env.update, Except.map, x0, y0]
    have init1 : first.init "#1" b = .ok both := by
      simp [first, both, params, Env.init, Env.update, Except.map, x1, y1]
    rw [Op.body, Op.steps, same_result]
    rw [declare_steps false 6 _ _ rx init0, declare_steps false 3 _ _ ry init1]
    apply finish
    simp [Expr.eval, both, params, Env.read, x0, x1, y0, y1]
    rfl

theorem local_trace {x y : String} (h : [x, y, "#0", "#1"].Nodup)
    (op : Op) (a b : Value) (ys : List Local.Event) :
    Local.Observes (target x y op [a,b]) ys ↔ ys = [.returned (.bool (op.result a b))] := by
  have ok : (target x y op [a,b]).valid false = true := by
    cases op with
    | sameValue =>
      change (decide ([x, y, "#0", "#1"].Nodup) && true &&
        (decide ([y, "#0", "#1"].Nodup) && true && true)) = true
      rw [decide_eq_true h, decide_eq_true (List.nodup_cons.mp h).2]
      rfl
    | strictEq | strictNe =>
      change (decide ([x,y].Nodup) && true && true) = true
      simp [(fresh h).1]
  have ran : Local.Observes (target x y op [a,b]) [.returned (.bool (op.result a b))] := by
    let initial := Env.bind x true none (.bind y true none op.reserved)
    let half := Env.bind x true (some a) (.bind y true none op.reserved)
    have first : initial.init x a = .ok half := by simp [initial, half, Env.init, Env.update]
    have second : half.init y b = .ok (params x y a b op.reserved) := by
      simp [half, params, Env.init, Env.update, Except.map, (fresh h).1]
    have entered : enter .empty (target x y op [a,b]) .halt =
        .exec initial (.seq (.declare x true (.lit a))
          (.seq (.declare y true (.lit b)) (op.body x y))) (.scope .halt) := by
      cases op <;> rfl
    apply (observes_iff ..).mpr
    refine ⟨op.steps + 3 + 3, ?_⟩
    rw [start, if_pos ok, entered]
    simp only [Option.map]
    rw [declare_steps (e := .lit a) true _ _ _ rfl first]
    rw [declare_steps (e := .lit b) true _ _ _ rfl second]
    exact congrArg some (body_steps h op a b)
  exact ⟨fun he => he.unique ran, fun he => he.symm ▸ ran⟩

/-- Every modeled pair of primitive inputs has precisely the stated source
and target traces. The local machine starts at the call boundary. -/
def Correct (bytes : List UInt8) (entry x y : String) (op : Op) (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, x, y, op) ∧ ∀ a b : Value,
    (∀ xs, ByteTrace bytes entry a b xs ↔
      xs = [.initialized, .resolved entry, .normal (op.result a b)]) ∧
    (∀ ys, Local.Observes (f [a,b]) ys ↔ ys = [.returned (.bool (op.result a b))])

theorem certify {bytes entry x y op} {f : List Value → Stmt}
    (parsed : parse bytes = some (entry, x, y, op)) (generated : f = target x y op) :
    Correct bytes entry x y op f := by
  subst f
  obtain ⟨_, _, _, safe, _⟩ := parse_sound parsed
  exact ⟨parsed, fun a b => ⟨byte_trace (parse_sound parsed) a b, local_trace safe.1 op a b⟩⟩

theorem Correct.grammar {bytes entry x y op f} (h : Correct bytes entry x y op f) :
    Parses bytes entry x y op := parse_sound h.1

theorem Correct.call {bytes entry x y op f} (h : Correct bytes entry x y op f) (a b : Value)
    (r : Bool) : ByteTrace bytes entry a b [.initialized, .resolved entry, .normal r] ↔
      Local.Observes (f [a,b]) [.returned (.bool r)] := by
  rw [(h.2 a b).1, (h.2 a b).2]
  simp

theorem Correct.returns_true {bytes entry x y op f} (h : Correct bytes entry x y op f)
    (a b : Value) : Local.Observes (f [a,b]) [.returned (.bool true)] ↔ op.Holds a b := by
  rw [(h.2 a b).2]
  simp [Op.result]

/-- The contrast between the two source relations holds for every pair
of separately certified generated functions, even with different names. -/
theorem Correct.differ {bytes entry x y f bytes' entry' x' y' g}
    (same : Correct bytes entry x y .sameValue f)
    (strict : Correct bytes' entry' x' y' .strictEq g) (a b : Value) :
    (∃ r s, Local.Observes (f [a,b]) [.returned (.bool r)] ∧
      Local.Observes (g [a,b]) [.returned (.bool s)] ∧ r ≠ s) ↔ Exceptional a b := by
  simp [(same.2 a b).2, (strict.2 a b).2, differs_iff]

-- NaN is one language value. Opposite zeros compare strictly equal.
example : Op.sameValue.result (.number .nan) (.number .nan) = true := by decide
example : Op.strictEq.result (.number .nan) (.number .nan) = false := by decide
example : Op.sameValue.result (.number .negZero) (.number .zero) = false := by decide
example : Op.strictNe.result (.number .negZero) (.number .zero) = false := by decide

-- UTF-16 code unit identity includes lone surrogates and embedded NUL.
example : Op.strictEq.result (.string [0xd800, 0]) (.string [0xd800, 0]) = true := by decide
example : Op.sameValue.result (.string [0xd800]) (.string [0xfffd]) = false := by decide
example : Op.strictEq.result (.bigint 0) (.number .zero) = false := by decide

set_option maxRecDepth 4096 in
example : Correct "export function same(x,xx){return (Object . is(x,\nxx));}".toUTF8.data.toList
    "same" "x" "xx" .sameValue (fun args =>
      .seq (.declare "x" true (.lit (args[0]?.getD .undefined)))
        (.seq (.declare "xx" true (.lit (args[1]?.getD .undefined)))
          (.seq (.declare "#0" false (.read "x"))
            (.seq (.declare "#1" false (.read "xx"))
              (.ret (.sameValue (.read "#0") (.read "#1"))))))) :=
  certify (by decide) rfl

set_option maxRecDepth 4096 in
example : parse "export function diff(x, y) { return (((x)) !== (y)); }".toUTF8.data.toList =
    some ("diff", "x", "y", .strictNe) := by decide

set_option maxRecDepth 4096 in
example : parse "export function Object(x,y){return Object.is(x,y);}".toUTF8.data.toList = none :=
  by decide

set_option maxRecDepth 4096 in
example : parse "export function f(Object,y){return Object.is(Object,y);}".toUTF8.data.toList = none :=
  by decide

example : parse "export function f(x,y){return\r\nx===y;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x,y){return x!==x;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x,y){return x==y;}".toUTF8.data.toList = none := by decide

end Leaner.Source.Local.Equality
