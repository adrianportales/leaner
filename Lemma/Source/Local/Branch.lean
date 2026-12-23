import Lemma.Source.Local.Named

/-!
A strict two-parameter BigInt export with a comparison and two return
statements. An if without else falls through to the second return.
Either arm of an if/else and the first arm of an early return may use
braces. Both semicolons are required. No other statements are admitted.

Each of the three expressions is checked separately by the existing
named readers under the original binders. In particular a parenthesis
or operator from one expression cannot complete another expression.
-/
namespace Lemma.Source.Local.Branch

inductive Style where
  | early
  | ifElse
  deriving Repr, DecidableEq

structure Parts where
  entry : String
  first : String
  second : String
  style : Style
  test : List Char
  yes : List Char
  no : List Char
  deriving Repr, DecidableEq

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span fun c => c.isAlphanum || c == '_' || c == '$'
  (String.mk name, rest)

/-- Read to the matching closing parenthesis of if. The comparison
grammar validates every character inside these delimiters. -/
private def condition (depth : Nat) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: xs => do
    if c == ')' && depth == 0 then return ([], Infix.trim xs)
    let next := if c == '(' then depth + 1 else if c == ')' then depth - 1 else depth
    let (cs, tail) ← condition next xs
    return (c :: cs, tail)

/-- Preserve whitespace immediately following return. Named applies the
restricted line terminator rule to each return independently. -/
private def returning (xs : List Char) : Option (List Char × List Char) := do
  let (kw, xs) := word xs
  guard (kw == "return")
  let (value, ';' :: rest) := xs.span (· != ';') | none
  return (value, Infix.trim rest)

private def arm : List Char → Option (List Char × List Char)
  | '{' :: xs => do
    let (value, '}' :: rest) ← returning xs | none
    return (value, Infix.trim rest)
  | xs => returning xs

/-- Only an actual else creates a second branch scope. A fallthrough
return must occur at the top level of this function body. -/
private def alternative (xs : List Char) : Option (Style × List Char × List Char) := do
  let (kw, rest) := word xs
  if kw == "else" then return (.ifElse, ← arm (Infix.trim rest))
  return (.early, ← returning xs)

def splitModule (bytes : List UInt8) : Option Parts := do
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
  guard ([entry, x, y].all Infix.validName)
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "if")
  let '(' :: xs := Infix.trim xs | none
  let (test, xs) ← condition 0 xs
  let (yes, xs) ← arm xs
  let (style, no, '}' :: rest) ← alternative xs | none
  guard (Infix.trim rest).isEmpty
  return ⟨entry, x, y, style, Infix.trim test, yes, no⟩

/-- The wrapper gives one exact slice to the named expression grammar.
It contributes no expression tokens. -/
def Parts.module (p : Parts) (text : List Char) : List UInt8 :=
  ("export function " ++ p.entry ++ "(" ++ p.first ++ "," ++ p.second ++ "){return " ++
    String.mk text ++ ";}").toUTF8.data.toList

private def read (parser : List UInt8 → Option (String × String × String × α))
    (p : Parts) (text : List Char) : Option α := do
  let (entry, x, y, value) ← parser (p.module text)
  if entry = p.entry ∧ x = p.first ∧ y = p.second then some value else none

private theorem read_iff {parser : List UInt8 → Option (String × String × String × α)}
    {p text t} :
    read parser p text = some t ↔ parser (p.module text) = some (p.entry, p.first, p.second, t) := by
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

/-- The test must be a comparison, and each arm must be arithmetic. -/
def parse (bytes : List UInt8) : Option (String × String × String × Style × Predicate.Body) := do
  let p ← splitModule bytes
  guard (p.first ≠ p.second)
  let test ← read Named.parsePredicate p p.test
  let yes ← read Named.parse p p.yes
  let no ← read Named.parse p p.no
  match test with
  | .compare op l r => return (p.entry, p.first, p.second, p.style, .choose op l r yes no)
  | .choose .. => none

/-- The arithmetic and comparison witnesses all name the same parameters. -/
inductive Parses (bytes : List UInt8) : String → String → String → Style → Predicate.Body → Prop where
  | branch {p op l r yes no} (split : splitModule bytes = some p) (distinct : p.first ≠ p.second)
      (guarded : Named.parsePredicate (p.module p.test) =
        some (p.entry, p.first, p.second, .compare op l r))
      (positive : Named.parse (p.module p.yes) = some (p.entry, p.first, p.second, yes))
      (negative : Named.parse (p.module p.no) = some (p.entry, p.first, p.second, no)) :
      Parses bytes p.entry p.first p.second p.style (.choose op l r yes no)

theorem parse_iff {bytes entry x y style b} :
    parse bytes = some (entry, x, y, style, b) ↔ Parses bytes entry x y style b := by
  simp only [parse, bind, Option.bind_eq_some, read_iff]
  constructor
  · rintro ⟨p, split, witness, valid, test, guarded, yes, positive, no, negative, h⟩
    have distinct : p.first ≠ p.second := by
      intro eq
      simp [guard, eq] at valid
    cases test with
    | compare op l r =>
      cases h
      exact .branch split distinct guarded positive negative
    | choose => cases h
  · intro h
    cases h with
    | branch split distinct guarded positive negative =>
      exact ⟨_, split, (), by simp [guard, distinct], _, guarded, _, positive, _, negative, rfl⟩

theorem Parses.unique {bytes entry x y style b u v kind c}
    (h : Parses bytes entry x y style b) (g : Parses bytes entry u v kind c) :
    x = u ∧ y = v ∧ style = kind ∧ b = c := by
  cases Option.some.inj ((parse_iff.mpr h).symm.trans (parse_iff.mpr g))
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Recover the full binding and precedence derivations for each exact
slice. Each resolution uses the function's original parameter names. -/
theorem Parses.expressions {bytes entry x y style op l r yes no}
    (h : Parses bytes entry x y style (.choose op l r yes no)) :
    ∃ p g t f, splitModule bytes = some p ∧ p.style = style ∧
      Named.Resolves (p.module p.test) entry x y g ∧
      Named.Resolves (p.module p.yes) entry x y t ∧
      Named.Resolves (p.module p.no) entry x y f ∧
      Predicate.Parses (Named.positional entry g) entry (.compare op l r) ∧
      Infix.Parses (Named.positional entry t) entry yes ∧
      Infix.Parses (Named.positional entry f) entry no := by
  cases h with
  | branch split _ guarded positive negative =>
    obtain ⟨g, hg, test⟩ := (Named.certifyPredicate guarded rfl).grammar
    obtain ⟨t, ht, first⟩ := (Named.certify positive rfl).grammar
    obtain ⟨f, hf, second⟩ := (Named.certify negative rfl).grammar
    exact ⟨_, g, t, f, split, rfl, hg, ht, hf, test, first, second⟩

/-- The comparison is evaluated once, then the selected return supplies
the result. A fault in the comparison skips both returns. -/
def ByteTrace (bytes : List UInt8) (entry : String) (a : BigInt.Args)
    (xs : List Predicate.Event) : Prop :=
  ∃ x y style b v, Parses bytes entry x y style b ∧ Predicate.Evaluates a b v ∧
    xs = [.initialized, .resolved entry, .completed v]

theorem byte_trace {bytes entry x y style b} (h : Parses bytes entry x y style b)
    (a : BigInt.Args) (xs : List Predicate.Event) :
    ByteTrace bytes entry a xs ↔ xs = [.initialized, .resolved entry, .completed (b.eval a)] := by
  constructor
  · rintro ⟨_, _, _, _, v, parsed, ev, rfl⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := parsed.unique h
    rw [(Predicate.evaluates_iff ..).mp ev]
  · exact fun hx => ⟨_, _, _, _, _, h, (Predicate.evaluates_iff ..).mpr rfl, hx⟩

private def parameters (x y : String) (s : Stmt) (args : List Value) : Stmt :=
  .seq (.declare x true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare y true (.lit (args[1]?.getD .undefined))) s)

/-- Project the expressions already translated by Named. The shape
lemmas exclude the fallback in every use below. -/
private def returned (f : List Value → Stmt) : Expr :=
  match f [] with
  | .seq _ (.seq _ (.ret e)) => e
  | _ => .lit .undefined

private theorem arithmetic_shape (x y : String) (t : BigInt.Term) :
    Named.target x y t = parameters x y (.ret (returned (Named.target x y t))) := rfl

private theorem comparison_shape (x y : String) (b : Predicate.Body) :
    Named.predicateTarget x y b = parameters x y (.ret (returned (Named.predicateTarget x y b))) := rfl

private def Style.code (g yes no : Expr) : Style → Stmt
  | .early => .seq (.branch g (.ret yes) .skip) (.ret no)
  | .ifElse => .branch g (.ret yes) (.ret no)

/-- The parser accepts only a comparison with two alternatives. A bare
comparison has no Branch certificate. -/
def target (x y : String) (style : Style) : Predicate.Body → List Value → Stmt
  | .choose op l r yes no =>
    parameters x y (style.code (returned (Named.predicateTarget x y (.compare op l r)))
      (returned (Named.target x y yes)) (returned (Named.target x y no)))
  | .compare op l r => Named.predicateTarget x y (.compare op l r)

private def frame (x y : String) (a : BigInt.Args) : Env :=
  .bind x true (some (.bigint a.first))
    (.bind y true (some (.bigint a.second)) (.scope .empty))

private def event : Except Fault Value → Local.Event
  | .ok v => .returned v
  | .error f => .threw f

private theorem declare_step {env next : Env} {x : String} {v : Value} (k : Kont)
    (h : env.init x v = .ok next) :
    machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], .unwind next .normal k) := by
  have edge : machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], match env.init x v with
        | .ok new => .unwind new .normal k
        | .error f => .unwind env (.thrown f) k) := rfl
  rw [edge, h]

private theorem with_parameters {x y : String} (distinct : x ≠ y) (a : BigInt.Args)
    {s : Stmt} {ys : List Local.Event} {n : Nat}
    (empty : s.bindings = [])
    (valid : (parameters x y s [.bigint a.first, .bigint a.second]).valid false = true)
    (run : machine.run n (.exec (frame x y a) s (.scope .halt)) = (ys, .done)) :
    Local.Observes (parameters x y s [.bigint a.first, .bigint a.second]) ys := by
  let initial : Env := Env.bind x true none (.bind y true none (.scope .empty))
  let half : Env := Env.bind x true (some (.bigint a.first)) (.bind y true none (.scope .empty))
  let args := [Value.bigint a.first, Value.bigint a.second]
  have entered : enter .empty (parameters x y s args) .halt =
      .exec initial (parameters x y s args) (.scope .halt) := by
    simp [enter, parameters, Stmt.bindings, empty, Env.enter, initial]
  have first : initial.init x (.bigint a.first) = .ok half := by
    simp [initial, half, Env.init, Env.update]
  have second : half.init y (.bigint a.second) = .ok (frame x y a) := by
    simp [half, frame, Env.init, Env.update, Except.map, distinct]
  apply (observes_iff ..).mpr
  refine ⟨n + 6, ?_⟩
  rw [start, if_pos valid, entered]
  let rest := Stmt.seq (.declare y true (.lit (.bigint a.second))) s
  change some (machine.run (n + 5) (.exec initial (.declare x true (.lit (.bigint a.first)))
    (.next rest (.scope .halt)))) = _
  rw [Machine.run, declare_step _ first]
  change some (machine.run (n + 2) (.exec half (.declare y true (.lit (.bigint a.second)))
    (.next s (.scope .halt)))) = _
  rw [Machine.run, declare_step _ second]
  exact congrArg some run

private theorem ret_step (env : Env) (e : Expr) (k : Kont) :
    machine.step (.exec env (.ret e) k) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) k
        | .error f => .unwind env (.thrown f) k) := rfl

private theorem returning_trace {x y : String} (distinct : x ≠ y) (a : BigInt.Args) (e : Expr) :
    Local.Observes (parameters x y (.ret e) [.bigint a.first, .bigint a.second])
      [event (e.eval (frame x y a))] := by
  refine with_parameters distinct a (n := 3) rfl ?_ ?_
  · change (decide ([x, y].Nodup) && true && true) = true
    simp [distinct]
  · rw [Machine.run, ret_step]
    cases e.eval (frame x y a) <;> rfl

private theorem arm_event {bytes entry x y t} (distinct : x ≠ y) (a : BigInt.Args)
    (parsed : Named.parse bytes = some (entry, x, y, t)) :
    event ((returned (Named.target x y t)).eval (frame x y a)) =
      (Predicate.fromInt (t.eval a)).localEvent := by
  have h := ((Named.certify parsed rfl).2 a).2
  rw [arithmetic_shape] at h
  have eq := (List.cons.inj ((h _).mp (returning_trace distinct a _))).1
  rw [eq]
  cases t.eval a <;> rfl

private def testValue : Except Unit Bool → Except Fault Value
  | .ok b => .ok (.bool b)
  | .error () => .error .rangeError

private theorem guard_eval {bytes entry x y op l r} (distinct : x ≠ y) (a : BigInt.Args)
    (parsed : Named.parsePredicate bytes = some (entry, x, y, .compare op l r)) :
    (returned (Named.predicateTarget x y (.compare op l r))).eval (frame x y a) =
      testValue (Predicate.test a op l r) := by
  have h := ((Named.certifyPredicate parsed rfl).2 a).2
  rw [comparison_shape] at h
  have eq := (List.cons.inj ((h _).mp (returning_trace distinct a _))).1
  have inj {a b} (same : event a = event b) : a = b := by
    cases a <;> cases b <;> cases same <;> rfl
  apply inj
  rw [eq, Predicate.Body.eval]
  cases Predicate.test a op l r <;> rfl

private theorem eval_scope (e : Expr) (env : Env) : e.eval (.scope env) = e.eval env := by
  induction e <;> simp_all only [Expr.eval, Env.read, ArrayRef.read_scope, Collection.Query.eval_scope]

private theorem branch_step (env : Env) (g : Expr) (yes no : Stmt) (k : Kont) :
    machine.step (.exec env (.branch g yes no) k) =
      some ([], match g.eval env with
        | .ok v => enter env (if v.truthy then yes else no) k
        | .error f => .unwind env (.thrown f) k) := rfl

/-- With an early return, only normal completion of the empty branch
resumes the second statement. Return and throw both discard it. -/
private theorem branch_steps (env : Env) (style : Style) (g yes no : Expr) :
    machine.run 8 (.exec env (style.code g yes no) (.scope .halt)) =
      ([event ((Expr.choose g yes no).eval env)], .done) := by
  rw [Expr.eval]
  cases style with
  | early =>
    change machine.run 7 (.exec env (.branch g (.ret yes) .skip)
      (.next (.ret no) (.scope .halt))) = _
    rw [Machine.run, branch_step]
    cases g.eval env with
    | error => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases h : v.truthy
      · change machine.run 3 (.exec env (.ret no) (.scope .halt)) = ([event (no.eval env)], .done)
        rw [Machine.run, ret_step]
        cases no.eval env <;> rfl
      · change machine.run 6 (.exec (.scope env) (.ret yes)
          (.scope (.next (.ret no) (.scope .halt)))) = ([event (yes.eval env)], .done)
        rw [Machine.run, ret_step, eval_scope]
        cases yes.eval env <;> rfl
  | ifElse =>
    rw [Style.code, Machine.run, branch_step]
    cases g.eval env with
    | error => rfl
    | ok v =>
      simp only [bind, Except.bind]
      cases h : v.truthy
      · change machine.run 7 (.exec (.scope env) (.ret no) (.scope (.scope .halt))) =
          ([event (no.eval env)], .done)
        rw [Machine.run, ret_step, eval_scope]
        cases no.eval env <;> rfl
      · change machine.run 7 (.exec (.scope env) (.ret yes) (.scope (.scope .halt))) =
          ([event (yes.eval env)], .done)
        rw [Machine.run, ret_step, eval_scope]
        cases yes.eval env <;> rfl

theorem local_trace {bytes entry x y style b} (h : Parses bytes entry x y style b)
    (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (target x y style b [.bigint a.first, .bigint a.second]) ys ↔
      ys = [(b.eval a).localEvent] := by
  suffices observed : Local.Observes (target x y style b [.bigint a.first, .bigint a.second])
      [(b.eval a).localEvent] from
    ⟨fun hs => hs.unique observed, fun hy => hy.symm ▸ observed⟩
  cases h with
  | @branch p op l r yes no _ distinct guarded positive negative =>
    rw [target]
    refine with_parameters distinct a (n := 8) ?_ ?_ ?_
    · cases p.style <;> rfl
    · cases p.style <;>
        change (decide ([p.first, p.second].Nodup) && true && true) = true <;>
        simp [distinct]
    · rw [branch_steps, Expr.eval, guard_eval distinct a guarded, Predicate.Body.eval]
      cases Predicate.test a op l r with
      | error => rfl
      | ok b =>
        cases b
        · exact congrArg (fun e => ([e], State.done)) (arm_event distinct a negative)
        · exact congrArg (fun e => ([e], State.done)) (arm_event distinct a positive)

def Correct (bytes : List UInt8) (entry x y : String) (style : Style) (b : Predicate.Body)
    (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, x, y, style, b) ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, .completed (b.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [(b.eval a).localEvent])

theorem certify {bytes entry x y style b f}
    (parsed : parse bytes = some (entry, x, y, style, b))
    (generated : f = target x y style b) : Correct bytes entry x y style b f := by
  subst f
  have h := parse_iff.mp parsed
  exact ⟨parsed, fun a => ⟨byte_trace h a, local_trace h a⟩⟩

theorem Correct.grammar {bytes entry x y style b f} (h : Correct bytes entry x y style b f) :
    Parses bytes entry x y style b :=
  parse_iff.mp h.1

theorem Correct.call {bytes entry x y style b f} (h : Correct bytes entry x y style b f)
    (a : BigInt.Args) (v : Predicate.Outcome) :
    ByteTrace bytes entry a [.initialized, .resolved entry, .completed v] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [v.localEvent] := by
  rw [(h.2 a).1, (h.2 a).2]
  constructor
  · intro eq
    have same : v = b.eval a := by simpa using eq
    rw [same]
  · intro eq
    have inj {r s : Predicate.Outcome} (h : r.localEvent = s.localEvent) : r = s := by
      cases r <;> cases s <;> cases h <;> rfl
    rw [inj (List.cons.inj eq).1]

/-- Any two certified exports with the same comparison and arithmetic
terms agree, even if one uses an early return and one uses else. -/
theorem Correct.equivalent {bytes entry x y style b f bytes' entry' x' y' style' f'}
    (h : Correct bytes entry x y style b f) (h' : Correct bytes' entry' x' y' style' b f')
    (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      Local.Observes (f' [.bigint a.first, .bigint a.second]) ys := by
  rw [(h.2 a).2, (h'.2 a).2]

/-- Prove the observed event by deriving just the chosen source path. -/
theorem Correct.evaluates {bytes entry x y style b f a v} (h : Correct bytes entry x y style b f)
    (ev : Predicate.Evaluates a b v) :
    Local.Observes (f [.bigint a.first, .bigint a.second]) [v.localEvent] :=
  (h.call a v).mp ⟨_, _, _, _, _, h.grammar, ev, rfl⟩

private def division : Predicate.Body :=
  .choose .strictEq .second (.lit 0) (.lit 0) (.binary .div .first .second)

set_option maxRecDepth 4096 in
private theorem safe :
    Correct "export function safe(x,y){if(y===0n) {return 0n;} return x/y;}".toUTF8.data.toList
      "safe" "x" "y" .early division (target "x" "y" .early division) :=
  certify (by decide) rfl

-- The skipped division by zero must have no effect for any numerator.
example (x : Int) :
    Local.Observes (target "x" "y" .early division [.bigint x, .bigint 0])
      [.returned (.bigint 0)] :=
  safe.evaluates (a := ⟨x, 0⟩) (v := Predicate.fromInt (.ok 0)) (.yes rfl rfl)

private def reversed : Predicate.Body :=
  .choose .strictEq .second (.lit 0) (.binary .div .first .second) (.lit 0)

set_option maxRecDepth 4096 in
private theorem unsafeDivision :
    Correct "export function f(x,y){if(y===0n)return x/y;else{return 0n;}}".toUTF8.data.toList
      "f" "x" "y" .ifElse reversed (target "x" "y" .ifElse reversed) :=
  certify (by decide) rfl

-- The same division is now on the taken path.
example (x : Int) :
    Local.Observes (target "x" "y" .ifElse reversed [.bigint x, .bigint 0])
      [.threw .rangeError] :=
  unsafeDivision.evaluates (a := ⟨x, 0⟩) (v := Predicate.fromInt (.error ())) (.yes rfl rfl)

set_option maxRecDepth 4096 in
example : parse "export function f(x,y){if(x<y)return x;else{return\ny;}}".toUTF8.data.toList =
    none := by decide

set_option maxRecDepth 4096 in
example : parse "export function f(x,y){if(x<y?x:y)return x;return y;}".toUTF8.data.toList =
    none := by decide

end Lemma.Source.Local.Branch
