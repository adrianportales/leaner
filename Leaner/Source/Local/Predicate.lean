import Leaner.Source.Local.Infix

/-!
Comparisons of BigInt arithmetic expressions, optionally followed by a
conditional with BigInt alternatives. The grammar admits no comparison
chains. A comparison therefore always receives exactly two BigInts.
-/
namespace Leaner.Source.Local.Predicate

inductive Op where
  | lt | le | gt | ge | strictEq | strictNe | eq | ne
  deriving Repr, DecidableEq

inductive Body where
  | compare (op : Op) (left right : BigInt.Term)
  | choose (op : Op) (left right yes no : BigInt.Term)
  deriving Repr, DecidableEq

/-- Consume the longest matching token without skipping interior whitespace. -/
private def operator : List Char → Option (Op × List Char)
  | '=' :: '=' :: '=' :: xs => some (.strictEq, Infix.trim xs)
  | '!' :: '=' :: '=' :: xs => some (.strictNe, Infix.trim xs)
  | '=' :: '=' :: xs => some (.eq, Infix.trim xs)
  | '!' :: '=' :: xs => some (.ne, Infix.trim xs)
  | '<' :: '=' :: xs => some (.le, Infix.trim xs)
  | '>' :: '=' :: xs => some (.ge, Infix.trim xs)
  | '<' :: xs => some (.lt, Infix.trim xs)
  | '>' :: xs => some (.gt, Infix.trim xs)
  | _ => none

private def arithmetic (xs : List Char) := Infix.expression (xs.length + 1) xs

private abbrev Reader := List Char → Option (Body × List Char)

private def comparison : Reader := fun xs => do
  let (l, afterL) ← arithmetic xs
  let (op, beforeR) ← operator afterL
  let (r, afterR) ← arithmetic beforeR
  return (.compare op l r, afterR)

private def group (inside : Reader) : Reader
  | '(' :: xs => do
    let (body, ')' :: rest) ← inside (Infix.trim xs) | none
    return (body, Infix.trim rest)
  | _ => none

private def finish : Body → Reader
  | .compare op l r, '?' :: xs => do
    let (y, ':' :: afterY) ← arithmetic (Infix.trim xs) | none
    let (n, rest) ← arithmetic (Infix.trim afterY)
    return (.choose op l r y n, rest)
  | body, rest => some (body, rest)

/-- A leading parenthesis can belong to the arithmetic left operand,
the whole comparison, or the whole conditional. -/
private def expression : Nat → Reader
  | 0 => fun _ => none
  | k + 1 => fun xs => do
    let (body, rest) ← comparison xs <|> group (expression k) xs
    finish body rest

def parse (bytes : List UInt8) (entry : String) : Option Body := do
  let xs ← Infix.header bytes entry
  let (t, rest) ← expression (xs.length + 1) xs
  if Infix.complete rest then some t else none

/-- Consume a maximal arithmetic operand with a checked precedence tree. -/
def Operand (xs : List Char) (t : BigInt.Term) (rest : List Char) : Prop :=
  arithmetic xs = some (t, rest) ∧ Infix.Derives (some .sum) xs t rest

/-- Every arithmetic operand has a precedence derivation in the infix
grammar. Parentheses on either side of the comparison remain accounted for. -/
inductive Derives : List Char → Body → List Char → Prop where
  | compare {xs l afterL op beforeR r rest}
      (left : Operand xs l afterL)
      (token : operator afterL = some (op, beforeR))
      (right : Operand beforeR r rest) :
      Derives xs (.compare op l r) rest
  | group {xs body rest} (rejected : comparison ('(' :: xs) = none)
      (h : Derives (Infix.trim xs) body (')' :: rest)) :
      Derives ('(' :: xs) body (Infix.trim rest)
  | choose {xs op l r beforeY y afterY n rest}
      (test : Derives xs (.compare op l r) ('?' :: beforeY))
      (yes : Operand (Infix.trim beforeY) y (':' :: afterY))
      (no : Operand (Infix.trim afterY) n rest) :
      Derives xs (.choose op l r y n) rest

private theorem arithmetic_sound {xs t rest} (h : arithmetic xs = some (t, rest)) :
    Operand xs t rest :=
  ⟨h, Infix.expression_sound (xs.length + 1) h⟩

private def Sound (reader : Reader) : Prop :=
  ∀ {xs body rest}, reader xs = some (body, rest) → Derives xs body rest

private theorem comparison_sound : Sound comparison := by
  intro xs body rest h
  simp only [comparison, bind, Option.bind_eq_some] at h
  obtain ⟨⟨l, afterL⟩, hl, ⟨op, beforeR⟩, hop, ⟨r, afterR⟩, hr, h⟩ := h
  cases h
  exact .compare (arithmetic_sound hl) hop (arithmetic_sound hr)

private theorem group_sound {inside} (ih : Sound inside) {xs body rest}
    (rejected : comparison xs = none) (h : group inside xs = some (body, rest)) :
    Derives xs body rest := by
  unfold group at h
  split at h
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨⟨b, tail⟩, hb, h⟩ := h
    split at h
    · cases h
      simp_all only [Prod.mk.injEq, and_self, true_and]
      exact .group rejected (ih hb)
    · contradiction
  · contradiction

private theorem finish_sound {xs b mid body rest} (parsed : Derives xs b mid)
    (h : finish b mid = some (body, rest)) : Derives xs body rest := by
  unfold finish at h
  split at h
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨⟨y, afterY⟩, hy, h⟩ := h
    split at h
    · simp only [bind, Option.bind_eq_some] at h
      obtain ⟨⟨n, afterN⟩, hn, h⟩ := h
      cases h
      simp_all only [Prod.mk.injEq, and_self, true_and]
      exact .choose parsed (arithmetic_sound hy) (arithmetic_sound hn)
    · contradiction
  · cases h
    exact parsed

private theorem expression_sound (fuel : Nat) : Sound (expression fuel) := by
  induction fuel with
  | zero =>
    intro xs body rest h
    contradiction
  | succ k ih =>
    intro xs body rest h
    simp only [expression, bind, Option.bind_eq_some] at h
    obtain ⟨⟨b, mid⟩, hb, h⟩ := h
    refine finish_sound (b := b) (mid := mid) ?_ h
    cases he : comparison xs with
    | none =>
      simp [he] at hb
      exact group_sound ih he hb
    | some value =>
      simp [he] at hb
      subst value
      exact comparison_sound he

def Parses (bytes : List UInt8) (entry : String) (body : Body) : Prop :=
  ∃ xs rest, Infix.header bytes entry = some xs ∧ Derives xs body rest ∧ Infix.complete rest

theorem parse_sound {bytes : List UInt8} {entry : String} {body : Body}
    (h : parse bytes entry = some body) : Parses bytes entry body := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨xs, hh, ⟨t, rest⟩, ht, h⟩ := h
  split at h
  · cases h
    exact ⟨_, _, hh, expression_sound _ ht, by assumption⟩
  · contradiction

private theorem drop_bound (xs : List Char) (p : Char → Bool) :
    (xs.dropWhile p).length ≤ xs.length := by
  have eq := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := xs))
  rw [List.length_append] at eq
  omega

/-- The input length bounds the nesting of grouped expressions. The final
suffix may still start a conditional. -/
private theorem replay {xs body rest} (h : Derives xs body rest) (n : Nat)
    (hn : xs.length ≤ n) : expression (n + 1) xs = finish body rest := by
  induction h generalizing n with
  | @compare xs l afterL op beforeR r rest hl hop hr =>
    have hc : comparison xs = some (.compare op l r, rest) := by
      simp [comparison, hl.1, hop, hr.1]
    rw [expression]
    simp [hc]
  | @group xs body rest rejected parsed ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have inner : expression (n + 1) (Infix.trim xs) = some (body, ')' :: rest) := by
        have le : (Infix.trim xs).length ≤ xs.length := drop_bound xs _
        rw [ih n (Nat.le_trans le (Nat.le_of_succ_le_succ hn))]
        cases body <;> rfl
      rw [expression]
      simp [rejected, group, inner]
  | choose guard yes no ih =>
    rw [ih n hn]
    simp [finish, yes.1, no.1]

theorem parse_complete {bytes : List UInt8} {entry : String} {body : Body}
    (h : Parses bytes entry body) : parse bytes entry = some body := by
  obtain ⟨xs, rest, hx, derivation, endOfBody⟩ := h
  have done : finish body rest = some (body, rest) := by
    unfold Infix.complete at endOfBody
    split at endOfBody
    · cases body <;> rfl
    · contradiction
  simp [parse, hx, replay derivation xs.length (Nat.le_refl _), done, endOfBody]

theorem Parses.unique {bytes : List UInt8} {entry : String} {b c : Body}
    (left : Parses bytes entry b) (right : Parses bytes entry c) : b = c :=
  Option.some.inj ((parse_complete left).symm.trans (parse_complete right))

/-- Strict and abstract equality agree on two primitive BigInts. -/
def Op.apply (op : Op) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y)
  | .le => decide (x ≤ y)
  | .gt => decide (y < x)
  | .ge => decide (y ≤ x)
  | .strictEq | .eq => decide (x = y)
  | .strictNe | .ne => !(decide (x = y))

/-- Evaluate the left operand first even for greater-than comparisons. -/
def test (a : BigInt.Args) (op : Op) (l r : BigInt.Term) : Except Unit Bool := do
  let x ← l.eval a
  let y ← r.eval a
  return op.apply x y

inductive Outcome where
  | bool (b : Bool)
  | bigint (x : Int)
  | rangeError
  deriving Repr, DecidableEq

def fromInt : Except Unit Int → Outcome
  | .ok n => .bigint n
  | .error () => .rangeError

def Body.eval (a : BigInt.Args) : Body → Outcome
  | .compare op l r =>
    match test a op l r with
    | .ok b => .bool b
    | .error () => .rangeError
  | .choose op l r y n =>
    match test a op l r with
    | .ok b => fromInt ((if b then y else n).eval a)
    | .error () => .rangeError

/-- Branch rules require a derivation only for the selected arm. If the
guard fails, neither alternative contributes to the observable outcome. -/
inductive Evaluates (a : BigInt.Args) : Body → Outcome → Prop where
  | compared {op l r b} (h : test a op l r = .ok b) :
      Evaluates a (.compare op l r) (.bool b)
  | failed {op l r} (h : test a op l r = .error ()) :
      Evaluates a (.compare op l r) .rangeError
  | yes {op l r y n result} (h : test a op l r = .ok true) (e : y.eval a = result) :
      Evaluates a (.choose op l r y n) (fromInt result)
  | no {op l r y n result} (h : test a op l r = .ok false) (e : n.eval a = result) :
      Evaluates a (.choose op l r y n) (fromInt result)
  | failedGuard {op l r y n} (h : test a op l r = .error ()) :
      Evaluates a (.choose op l r y n) .rangeError

theorem evaluates_iff (a : BigInt.Args) (body : Body) (v : Outcome) :
    Evaluates a body v ↔ v = body.eval a := by
  constructor
  · intro h
    cases h with
    | compared h | failed h | failedGuard h => simp [Body.eval, h]
    | yes h e | no h e => simp [Body.eval, h, e]
  · rintro rfl
    cases body with
    | compare op l r =>
      rw [Body.eval]
      cases h : test a op l r with
      | ok b => exact .compared h
      | error => exact .failed h
    | choose op l r y n =>
      rw [Body.eval]
      cases h : test a op l r with
      | ok b => cases b <;> first | exact .yes h rfl | exact .no h rfl
      | error => exact .failedGuard h

inductive Event where
  | initialized
  | resolved (name : String)
  | completed (v : Outcome)
  | visibleWrite (name : String)
  | external (name : String)
  deriving Repr, DecidableEq

/-- One strict call after successful initialization and export resolution. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args) (xs : List Event) : Prop :=
  ∃ body v, Parses bytes entry body ∧ Evaluates a body v ∧
    xs = [.initialized, .resolved entry, .completed v]

theorem byte_trace {bytes : List UInt8} {entry : String} {body : Body}
    (h : parse bytes entry = some body) (a : BigInt.Args) (xs : List Event) :
    ByteTrace bytes entry a xs ↔ xs = [.initialized, .resolved entry, .completed (body.eval a)] := by
  constructor
  · rintro ⟨other, v, parsed, ev, rfl⟩
    obtain rfl := parsed.unique (parse_sound h)
    rw [(evaluates_iff ..).mp ev]
  · intro hx
    exact ⟨body, body.eval a, parse_sound h, (evaluates_iff ..).mpr rfl, hx⟩

private def Op.bin : Op → BinOp
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .strictEq | .strictNe => .strictEq
  | .eq | .ne => .eq

private def Op.negative : Op → Bool
  | .strictNe | .ne => true
  | _ => false

private def guardExpr (op : Op) (l r : BigInt.Term) : Expr :=
  let e := Expr.bin op.bin (term l) (term r)
  if op.negative then .negated e else e

def Body.expr : Body → Expr
  | .compare op l r => guardExpr op l r
  | .choose op l r y n => .choose (guardExpr op l r) (term y) (term n)

private theorem less (x y : Int) :
    binary .lt (.bigint x) (.bigint y) = .ok (.bool (decide (x < y))) := by
  change Except.ok (ε := Fault) (Value.bool (some (decide (x < y)) == some true)) =
    .ok (.bool (decide (x < y)))
  cases decide (x < y) <;> rfl

private theorem lessEq (x y : Int) :
    binary .le (.bigint x) (.bigint y) = .ok (.bool (decide (x ≤ y))) := by
  change Except.ok (ε := Fault) (Value.bool (some (decide (y < x)) == some false)) =
    .ok (.bool (decide (x ≤ y)))
  by_cases h : x ≤ y <;> simp [h] <;> omega

private theorem compare_bigint (op : Op) (x y : Int) :
    binary op.bin (.bigint x) (.bigint y) =
      .ok (.bool (if op.negative then !(op.apply x y) else op.apply x y)) := by
  cases op with
  | lt => exact less x y
  | le => exact lessEq x y
  | gt => exact less y x
  | ge => exact lessEq y x
  | eq => rfl
  | ne => simp only [Op.negative, Op.apply, Bool.not_not]; rfl
  | strictEq | strictNe => simp [Op.bin, Op.negative, Op.apply, binary, Value.strictEq]

private def returning (e : Expr) (args : List Value) : Stmt :=
  .seq (.declare "a" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "b" true (.lit (args[1]?.getD .undefined))) (.ret e))

def target (body : Body) := returning body.expr

private def frame (a : BigInt.Args) : Env :=
  .bind "a" true (some (.bigint a.first))
    (.bind "b" true (some (.bigint a.second)) (.scope .empty))

private def event : Except Fault Value → Local.Event
  | .ok v => .returned v
  | .error f => .threw f

private theorem returning_trace (e : Expr) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (returning e [.bigint a.first, .bigint a.second]) ys ↔
      ys = [event (e.eval (frame a))] := by
  have h : Local.Observes (returning e [.bigint a.first, .bigint a.second])
      [event (e.eval (frame a))] := by
    apply (observes_iff ..).mpr
    refine ⟨9, ?_⟩
    change some (machine.run 3 (.exec (frame a) (.ret e) (.scope .halt))) = _
    have edge : machine.step (.exec (frame a) (.ret e) (.scope .halt)) =
        some ([], match e.eval (frame a) with
          | .ok x => .unwind (frame a) (.returned x) (.scope .halt)
          | .error f => .unwind (frame a) (.thrown f) (.scope .halt)) := rfl
    rw [Machine.run, edge]
    cases e.eval (frame a) <;> rfl
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

private def Outcome.value : Outcome → Except Fault Value
  | .bool b => .ok (.bool b)
  | .bigint x => .ok (.bigint x)
  | .rangeError => .error .rangeError

def Outcome.localEvent (v : Outcome) : Local.Event := event v.value

/-- Reuse the formula preservation theorem for each operand evaluated in
the same parameter environment. -/
private theorem eval_term (a : BigInt.Args) (t : BigInt.Term) :
    (term t).eval (frame a) = (fromInt (t.eval a)).value := by
  have eq := (Formula.local_trace t a _).mp ((returning_trace (term t) a _).mpr rfl)
  cases h : (term t).eval (frame a) <;> cases ht : t.eval a <;>
    simp [h, ht, event, bigIntEvent] at eq <;> simp [eq, fromInt, Outcome.value]

private theorem raw_guard (a : BigInt.Args) (op : Op) (l r : BigInt.Term) :
    (Expr.bin op.bin (term l) (term r)).eval (frame a) =
      match test a op l r with
      | .ok b => .ok (.bool (if op.negative then !b else b))
      | .error () => .error .rangeError := by
  rw [Expr.eval, eval_term, eval_term, test]
  cases l.eval a with
  | error => rfl
  | ok x =>
    cases r.eval a with
    | error => rfl
    | ok y => exact compare_bigint op x y

private theorem guard_eval (a : BigInt.Args) (op : Op) (l r : BigInt.Term) :
    (guardExpr op l r).eval (frame a) =
      match test a op l r with
      | .ok b => .ok (.bool b)
      | .error () => .error .rangeError := by
  unfold guardExpr
  split
  · rw [Expr.eval, raw_guard]
    cases test a op l r with
    | error => rfl
    | ok b =>
      rename_i neg
      rw [neg]
      cases b <;> rfl
  · rw [raw_guard]
    cases test a op l r <;> simp_all

private theorem eval_body (a : BigInt.Args) (body : Body) :
    body.expr.eval (frame a) = (body.eval a).value := by
  cases body with
  | compare op l r =>
    rw [Body.expr, guard_eval, Body.eval]
    cases test a op l r <;> rfl
  | choose op l r y n =>
    rw [Body.expr, Expr.eval, guard_eval, eval_term, eval_term, Body.eval]
    cases test a op l r with
    | error => rfl
    | ok b => cases b <;> rfl

theorem local_trace (body : Body) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (target body [.bigint a.first, .bigint a.second]) ys ↔
      ys = [(body.eval a).localEvent] := by
  rw [target, returning_trace, eval_body]
  rfl

def Correct (bytes : List UInt8) (entry : String) (body : Body)
    (f : List Value → Stmt) : Prop :=
  parse bytes entry = some body ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, .completed (body.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [(body.eval a).localEvent])

theorem certify {bytes : List UInt8} {entry : String} {body : Body}
    {f : List Value → Stmt} (parsed : parse bytes entry = some body)
    (matchesBody : f = target body) : Correct bytes entry body f := by
  subst f
  exact ⟨parsed, fun a => ⟨byte_trace parsed a, local_trace body a⟩⟩

theorem Correct.grammar {bytes : List UInt8} {entry : String} {body : Body}
    {f : List Value → Stmt} (h : Correct bytes entry body f) : Parses bytes entry body :=
  parse_sound h.1

theorem Correct.call {bytes : List UInt8} {entry : String} {body : Body}
    {f : List Value → Stmt} (h : Correct bytes entry body f) (a : BigInt.Args) (v : Outcome) :
    ByteTrace bytes entry a [.initialized, .resolved entry, .completed v] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [v.localEvent] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases v <;> cases body.eval a <;> simp [Outcome.localEvent, Outcome.value, event]

-- The comparison guard skips the division exactly when b is zero.
private def safe : Body :=
  .choose .strictEq .second (.lit 0) (.lit 0) (.binary .div .first .second)

set_option maxRecDepth 4096 in
private theorem checked_safe :
    Correct "export function safe(a,b){return (b===0n)?0n:a/b;}".toUTF8.data.toList
      "safe" safe (target safe) := certify (by decide) rfl

example (x : Int) (ys : List Local.Event) :
    Local.Observes (target safe [.bigint x, .bigint 0]) ys ↔
      ys = [.returned (.bigint 0)] :=
  (checked_safe.2 ⟨x, 0⟩).2 ys

-- Failure in the guard prevents either branch from returning.
example (x y : Int) :
    Body.eval ⟨x, y⟩ (.choose .ne (.binary .rem .first (.lit 0)) .second .first .second) =
      .rangeError := rfl

example : parse "export function f(a,b){return a ! = b;}".toUTF8.data.toList "f" = none :=
  by decide

example : parse "export function f(a,b){return a < b < 3n;}".toUTF8.data.toList "f" = none :=
  by decide

end Leaner.Source.Local.Predicate
