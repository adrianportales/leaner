import Lemma.Source.Local.Infix

/-!
Strict Boolean exports with one or two named parameters. The source language
has its own lexical binding, precedence grammar and short-circuit evaluation
rules. It requires a single return statement and an explicit semicolon.
-/
namespace Lemma.Source.Local.BooleanExpr

inductive Params where
  | one (name : String)
  | two (first second : String)
  deriving Repr, DecidableEq

inductive Term where
  | lit (value : Bool)
  | first | second
  | neg (body : Term)
  | conj (left right : Term)
  | disj (left right : Term)
  deriving Repr, DecidableEq

def Params.valid : Params → Bool
  | .one x => Infix.validName x
  | .two x y => Infix.validName x && Infix.validName y && decide (x ≠ y)

def Term.bound (p : Params) : Term → Bool
  | .first | .lit _ => true
  | .second => match p with | .one _ => false | .two .. => true
  | .neg e => e.bound p
  | .conj l r | .disj l r => l.bound p && r.bound p

inductive Op where
  | conj | disj
  deriving DecidableEq, Repr

inductive Token where
  | first | second
  | lit (value : Bool)
  | neg | opening | closing
  | binary (op : Op)
  deriving Repr, DecidableEq

private def namePart (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span namePart
  (String.mk name, rest)

private def parameters (xs : List Char) : Option (Params × List Char) := do
  let (x, xs) := word xs
  match Infix.trim xs with
  | ')' :: rest => return (.one x, rest)
  | ',' :: xs =>
    let (y, xs) := word xs
    let ')' :: rest := Infix.trim xs | none
    return (.two x y, rest)
  | _ => none

private def header (bytes : List UInt8) : Option (String × Params × List Char) := do
  guard (bytes.all (fun b => b < 128))
  let (kw, xs) := word (bytes.map (fun b => Char.ofNat b.toNat))
  guard (kw == "export")
  let (kw, xs) := word xs
  guard (kw == "function")
  let (entry, xs) := word xs
  guard (Infix.validName entry)
  let '(' :: xs := Infix.trim xs | none
  let (params, xs) ← parameters xs
  let '{' :: xs := Infix.trim xs | none
  let (kw, xs) := word xs
  guard (kw == "return")
  -- Keep line breaks here. A newline after return ends that statement.
  return (entry, params, xs.dropWhile (fun c => c == ' ' || c == '\t'))

private def resolve (p : Params) (name : String) : Option Token :=
  if name == "true" then some (.lit true)
  else if name == "false" then some (.lit false)
  else match p with
    | .one x => if x == name then some .first else none
    | .two x y =>
      if x == name then some .first
      else if y == name then some .second
      else none

/-- After the first token ordinary whitespace, including line breaks,
is allowed. The two characters of each binary operator must be adjacent. -/
private def lex (p : Params) : List Char → Option (Token × List Char)
  | '!' :: xs => some (.neg, Infix.trim xs)
  | '(' :: xs => some (.opening, Infix.trim xs)
  | ')' :: xs => some (.closing, Infix.trim xs)
  | '&' :: '&' :: xs => some (.binary .conj, Infix.trim xs)
  | '|' :: '|' :: xs => some (.binary .disj, Infix.trim xs)
  | xs => do
    let (name, rest) := xs.span namePart
    let token ← resolve p (String.mk name)
    return (token, Infix.trim rest)

private def tokens (p : Params) : Nat → List Char → Option (List Token)
  | 0, _ => none
  | k + 1, xs => do
    if Infix.complete xs then return []
    let (t, rest) ← lex p xs
    return t :: (← tokens p k rest)

private abbrev Reader := List Token → Option (Term × List Token)

private def primary (inside : Reader) : Reader
  | .first :: rest => some (.first, rest)
  | .second :: rest => some (.second, rest)
  | .lit b :: rest => some (.lit b, rest)
  | .opening :: xs => do
    let (t, .closing :: rest) ← inside xs | none
    return (t, rest)
  | _ => none

private def unary (inside : Reader) : Reader
  | .neg :: xs => do
    let (t, rest) ← unary inside xs
    return (.neg t, rest)
  | xs => primary inside xs

def Op.apply : Op → Term → Term → Term
  | .conj => .conj
  | .disj => .disj

private def extend (op : Op) (next : Reader) : Nat → Term → Reader
  | 0, _, _ => none
  | n + 1, left, .binary token :: xs =>
    if token = op then do
      let (right, rest) ← next xs
      extend op next n (op.apply left right) rest
    else some (left, .binary token :: xs)
  | _ + 1, left, rest => some (left, rest)

private def chain (n : Nat) (op : Op) (next : Reader) : Reader := fun xs => do
  let (left, rest) ← next xs
  extend op next n left rest

private def expression : Nat → Reader
  | 0 => fun _ => none
  | n + 1 => chain (n + 1) .disj (chain (n + 1) .conj (unary (expression n)))

def parse (bytes : List UInt8) : Option (String × Params × Term) := do
  let (entry, p, xs) ← header bytes
  guard p.valid
  let ts ← tokens p (xs.length + 1) xs
  let (t, rest) ← expression (ts.length + 1) ts
  if rest = [] ∧ t.bound p then some (entry, p, t) else none

def Op.operand : Op → Option Op
  | .conj => none
  | .disj => some .conj

/-- The unary grammar recurs on its right. Only the left side of a
binary operator can contain another ungrouped operator of the same rank. -/
inductive Derives : Option Op → List Token → Term → List Token → Prop where
  | first (xs) : Derives none (.first :: xs) .first xs
  | second (xs) : Derives none (.second :: xs) .second xs
  | lit (b xs) : Derives none (.lit b :: xs) (.lit b) xs
  | neg {xs t rest} (h : Derives none xs t rest) : Derives none (.neg :: xs) (.neg t) rest
  | group {xs t rest} (h : Derives (some .disj) xs t (.closing :: rest)) :
      Derives none (.opening :: xs) t rest
  | promote {p : Op} {xs t rest} (h : Derives p.operand xs t rest) :
      Derives (some p) xs t rest
  | binary {p : Op} {xs l mid r rest}
      (left : Derives (some p) xs l (.binary p :: mid))
      (right : Derives p.operand mid r rest) :
      Derives (some p) xs (p.apply l r) rest

private def Sound (level : Option Op) (reader : Reader) : Prop :=
  ∀ {xs t rest}, reader xs = some (t, rest) → Derives level xs t rest

private theorem primary_sound {inside : Reader} (ih : Sound (some .disj) inside) :
    Sound none (primary inside) := by
  intro xs t rest h
  unfold primary at h
  split at h
  · cases h
    exact .first _
  · cases h
    exact .second _
  · cases h
    exact .lit _ _
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨⟨v, tail⟩, parsed, h⟩ := h
    split at h
    · cases h
      simp_all only [Prod.mk.injEq, and_self, true_and]
      exact .group (ih parsed)
    · contradiction
  · contradiction

private theorem unary_sound {inside : Reader} (ih : Sound (some .disj) inside) :
    Sound none (unary inside) := by
  intro xs t rest h
  induction xs generalizing t with
  | nil => contradiction
  | cons tk xs step =>
    cases tk <;> try exact primary_sound ih h
    simp only [unary, bind, Option.bind_eq_some] at h
    obtain ⟨⟨v, tail⟩, parsed, h⟩ := h
    cases h
    exact .neg (step parsed)

private theorem extend_sound {p : Op} {next : Reader} (ih : Sound p.operand next)
    (n : Nat) {xs left mid t rest} (hl : Derives (some p) xs left mid)
    (h : extend p next n left mid = some (t, rest)) : Derives (some p) xs t rest := by
  induction n generalizing left mid with
  | zero => contradiction
  | succ n step =>
    cases mid with
    | nil => cases h; exact hl
    | cons tk tail =>
      cases tk with
      | binary op =>
        by_cases eq : op = p
        · subst op
          simp only [extend, if_true, bind, Option.bind_eq_some] at h
          obtain ⟨⟨right, after⟩, hr, h⟩ := h
          exact step (.binary hl (ih hr)) h
        · simp only [extend, eq, if_false] at h
          cases h
          exact hl
      | _ => cases h; exact hl

private theorem chain_sound {n : Nat} {p : Op} {next : Reader} (ih : Sound p.operand next) :
    Sound (some p) (chain n p next) := by
  intro xs t rest h
  simp only [chain, bind, Option.bind_eq_some] at h
  obtain ⟨⟨left, mid⟩, hl, h⟩ := h
  exact extend_sound ih _ (.promote (ih hl)) h

private theorem expression_sound (fuel : Nat) : Sound (some .disj) (expression fuel) := by
  induction fuel with
  | zero =>
    intro xs t rest h
    contradiction
  | succ _ ih => exact chain_sound (chain_sound (unary_sound ih))

def Parses (bytes : List UInt8) (entry : String) (p : Params) (t : Term) : Prop :=
  ∃ xs ts, header bytes = some (entry, p, xs) ∧ p.valid ∧
    tokens p (xs.length + 1) xs = some ts ∧ Derives (some .disj) ts t [] ∧ t.bound p

theorem parse_sound {bytes entry p t} (h : parse bytes = some (entry, p, t)) :
    Parses bytes entry p t := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨e, q, xs⟩, hh, witness, guardOk, ts, ht, ⟨tree, rest⟩, he, h⟩ := h
  have valid : q.valid = true := by
    cases h : q.valid <;> simp_all [guard]
  split at h
  · rename_i good
    obtain ⟨rfl, bound⟩ := good
    cases h
    exact ⟨_, _, hh, valid, ht, expression_sound _ he, bound⟩
  · contradiction

private def readLevel (n : Nat) : Option Op → Reader
  | none => unary (expression n)
  | some .conj => chain (n + 1) .conj (unary (expression n))
  | some .disj => expression (n + 1)

private theorem read_chain (n : Nat) (p : Op) :
    readLevel n (some p) = chain (n + 1) p (readLevel n p.operand) := by
  cases p <;> rfl

private def stops (p : Op) : List Token → Prop
  | .binary token :: _ => token ≠ p
  | _ => True

private def boundary : Option Op → List Token → Prop
  | none, _ => True
  | some .conj, rest => stops .conj rest
  | some .disj, rest => stops .conj rest ∧ stops .disj rest

private def tighter : Option Op → List Token → Prop
  | none, _ => True
  | some p, rest => boundary p.operand rest

private theorem Derives.consumes {q xs t rest} (h : Derives q xs t rest) :
    rest.length < xs.length := by
  induction h <;> simp only [List.length_cons] at * <;> omega

/-- Replay a grammar derivation. Every successful operator step consumes a
token, so the unconsumed suffix bounds the number of remaining steps. -/
private def Leading (q : Option Op) (xs : List Token) (t : Term) (rest : List Token) : Prop :=
  ∀ n, xs.length ≤ n → match q with
    | none => readLevel n none xs = some (t, rest)
    | some p => ∃ m, rest.length < m ∧
        readLevel n (some p) xs = extend p (readLevel n p.operand) m t rest

private theorem Leading.finished {q xs t rest} (h : Leading q xs t rest)
    (endOfLayer : boundary q rest) (n : Nat) (hn : xs.length ≤ n) :
    readLevel n q xs = some (t, rest) := by
  cases q with
  | none => exact h n hn
  | some p =>
    have stop : stops p rest := by
      cases p with
      | conj => exact endOfLayer
      | disj => exact endOfLayer.2
    obtain ⟨m, hm, eq⟩ := h n hn
    rw [eq]
    cases m with
    | zero => exfalso; omega
    | succ m =>
      cases rest with
      | nil => rfl
      | cons tk rest =>
        cases tk <;> try rfl
        simp only [stops] at stop
        simp [extend, stop]

private theorem leading {q xs t rest} (h : Derives q xs t rest) (endOfOperand : tighter q rest) :
    Leading q xs t rest := by
  induction h with
  | first | second | lit => exact fun _ _ => rfl
  | neg h ih =>
    intro n hn
    have read : unary (expression n) _ = some (_, _) :=
      ih trivial n (Nat.le_of_succ_le hn)
    simp [readLevel, unary, read]
  | group h ih =>
    rintro (_ | n) hn
    · simp at hn
    · have read := (ih trivial).finished ⟨trivial, trivial⟩ n (Nat.le_of_succ_le_succ hn)
      simp [readLevel] at read
      simp [readLevel, unary, primary, read]
  | @promote p xs t rest h ih =>
    have smaller : tighter p.operand rest := by cases p <;> trivial
    intro n hn
    have read := (ih smaller).finished endOfOperand n hn
    refine ⟨n + 1, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt h.consumes) hn), ?_⟩
    rw [read_chain]
    simp [chain, read]
  | @binary p xs l mid r rest left right ihl ihr =>
    have stop : tighter (some p) (.binary p :: mid) := by
      cases p with
      | conj => trivial
      | disj => exact fun h => nomatch h
    have smaller : tighter p.operand rest := by cases p <;> trivial
    intro n hn
    obtain ⟨m, hm, acc⟩ := ihl stop n hn
    have lt := left.consumes
    have rt := right.consumes
    simp only [List.length_cons] at lt hm
    have read := (ihr smaller).finished endOfOperand n (by omega)
    cases m with
    | zero => exfalso; omega
    | succ m =>
      refine ⟨m, by omega, ?_⟩
      rw [acc]
      simp [extend, read]

theorem parse_complete {bytes entry p t} (h : Parses bytes entry p t) :
    parse bytes = some (entry, p, t) := by
  obtain ⟨xs, ts, hh, valid, ht, he, bound⟩ := h
  have read : expression (ts.length + 1) ts = some (t, []) :=
    (leading he trivial).finished ⟨trivial, trivial⟩ _ (Nat.le_refl _)
  simp [parse, hh, guard, valid, ht, read, bound]

theorem Parses.unique {bytes entry p t u} (left : Parses bytes entry p t)
    (right : Parses bytes entry p u) : t = u := by
  cases Option.some.inj ((parse_complete left).symm.trans (parse_complete right))
  rfl

/-- The call protocol fixes arity. A unary function never receives a
second argument, and its expression cannot contain a second reference. -/
def Params.Input : Params → Type
  | .one _ => Bool
  | .two .. => Bool × Bool

def Params.pair : (p : Params) → p.Input → Bool × Bool
  | .one _ => fun b => (b, false)
  | .two .. => id

def Params.values : (p : Params) → p.Input → List Value
  | .one _ => fun b => [.bool b]
  | .two .. => fun a => [.bool a.1, .bool a.2]

def Term.eval (a : Bool × Bool) : Term → Bool
  | .first => a.1
  | .second => a.2
  | .lit b => b
  | .neg t => !(t.eval a)
  | .conj l r => l.eval a && r.eval a
  | .disj l r => l.eval a || r.eval a

/-- The short-circuit cases require no evaluation of the right operand. -/
inductive Evaluates (a : Bool × Bool) : Term → Bool → Prop where
  | first : Evaluates a .first a.1
  | second : Evaluates a .second a.2
  | lit (b) : Evaluates a (.lit b) b
  | neg {t b} (body : Evaluates a t b) : Evaluates a (.neg t) (!b)
  | andFalse {l r} (left : Evaluates a l false) : Evaluates a (.conj l r) false
  | andTrue {l r b} (left : Evaluates a l true) (right : Evaluates a r b) :
      Evaluates a (.conj l r) b
  | orTrue {l r} (left : Evaluates a l true) : Evaluates a (.disj l r) true
  | orFalse {l r b} (left : Evaluates a l false) (right : Evaluates a r b) :
      Evaluates a (.disj l r) b

theorem Term.evaluates (a : Bool × Bool) (t : Term) : Evaluates a t (t.eval a) := by
  induction t with
  | first => exact .first
  | second => exact .second
  | lit b => exact .lit b
  | neg _ ih => exact .neg ih
  | conj l r hl hr =>
    rw [Term.eval]
    cases h : l.eval a <;> rw [h] at hl
    · exact .andFalse hl
    · exact .andTrue hl hr
  | disj l r hl hr =>
    rw [Term.eval]
    cases h : l.eval a <;> rw [h] at hl
    · exact .orFalse hl hr
    · exact .orTrue hl

theorem Evaluates.result {a t b} (h : Evaluates a t b) : t.eval a = b := by
  induction h <;> simp_all [Term.eval]

/-- One strict module initialization, export resolution and ordinary call.
The trace type includes possible visible writes and external events. -/
def ByteTrace (bytes : List UInt8) (entry : String) (p : Params) (a : p.Input)
    (xs : List Source.Event) : Prop :=
  ∃ t b, Parses bytes entry p t ∧ Evaluates (p.pair a) t b ∧
    xs = [.initialized, .resolved entry, .normal b]

theorem byte_trace {bytes entry p t} (h : Parses bytes entry p t) (a : p.Input)
    (xs : List Source.Event) : ByteTrace bytes entry p a xs ↔
      xs = [.initialized, .resolved entry, .normal (t.eval (p.pair a))] := by
  constructor
  · rintro ⟨other, b, parsed, evaluated, result⟩
    rw [h.unique parsed, evaluated.result]
    exact result
  · exact fun eq => ⟨t, _, h, t.evaluates _, eq⟩

def Term.expr (p : Params) : Term → Expr
  | .first => match p with | .one x | .two x _ => .read x
  | .second => match p with | .one _ => .lit .undefined | .two _ y => .read y
  | .lit b => .lit (.bool b)
  | .neg e => .negated (e.expr p)
  | .conj l r => .andThen (l.expr p) (r.expr p)
  | .disj l r => .orElse (l.expr p) (r.expr p)

/-- This is the complete emitted statement, including mutable parameter
declarations and the default value for absent arguments. -/
def target (p : Params) (t : Term) (args : List Value) : Stmt :=
  match p with
  | .one x =>
    .seq (.declare x true (.lit (args[0]?.getD .undefined))) (.ret (t.expr p))
  | .two x y =>
    .seq (.declare x true (.lit (args[0]?.getD .undefined)))
      (.seq (.declare y true (.lit (args[1]?.getD .undefined))) (.ret (t.expr p)))

private def frame (p : Params) (a : Bool × Bool) : Env :=
  match p with
  | .one x => .bind x true (some (.bool a.1)) (.scope .empty)
  | .two x y =>
    .bind x true (some (.bool a.1)) (.bind y true (some (.bool a.2)) (.scope .empty))

/-- Induction follows just the operands evaluated by the source. In
particular neither short-circuit case needs a hypothesis about the value
of the skipped right-hand side. -/
private theorem Evaluates.target {p : Params} (valid : p.valid) {a t b}
    (h : Evaluates a t b) (bound : t.bound p) :
    (t.expr p).eval (frame p a) = .ok (.bool b) := by
  induction h with
  | first => cases p <;> simp [Term.expr, Expr.eval, frame, Env.read]
  | second =>
    cases p with
    | one => contradiction
    | two x y =>
      have distinct : x ≠ y := by simpa [Params.valid] using
        (Bool.and_eq_true_iff.mp valid).2
      simp [Term.expr, Expr.eval, frame, Env.read, distinct]
  | lit => rfl
  | neg _ ih => rw [Term.expr, Expr.eval, ih bound]; rfl
  | andFalse _ ih | orTrue _ ih =>
    rw [Term.expr, Expr.eval, ih (Bool.and_eq_true_iff.mp bound).1]
    rfl
  | andTrue _ _ hl hr | orFalse _ _ hl hr =>
    rw [Term.expr, Expr.eval, hl (Bool.and_eq_true_iff.mp bound).1]
    exact hr (Bool.and_eq_true_iff.mp bound).2

private theorem declare_step {env next : Env} {x : String} {v : Value} (k : Kont)
    (h : env.init x v = .ok next) :
    machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], .unwind next .normal k) := by
  have edge : machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], match env.init x v with
        | .ok new => .unwind new .normal k
        | .error f => .unwind env (.thrown f) k) := rfl
  rw [edge, h]

private theorem return_steps {env : Env} {e : Expr} {v : Value} (ev : e.eval env = .ok v) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([.returned v], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge, ev]
  rfl

theorem local_trace {p : Params} {t : Term} (valid : p.valid) (bound : t.bound p)
    (a : p.Input) (ys : List Local.Event) :
    Local.Observes (target p t (p.values a)) ys ↔
      ys = [.returned (.bool (t.eval (p.pair a)))] := by
  have h : Local.Observes (target p t (p.values a)) [.returned (.bool (t.eval (p.pair a)))] := by
    apply (observes_iff ..).mpr
    have ev := (t.evaluates (p.pair a)).target valid bound
    cases p with
    | one x =>
      let initial : Env := Env.bind x true none (.scope .empty)
      have first : initial.init x (.bool a) = .ok (frame (.one x) (a, false)) := by
        simp [initial, frame, Env.init, Env.update]
      have ok : (target (.one x) t [.bool a]).valid false = true := by rfl
      refine ⟨6, ?_⟩
      rw [Params.values, start, if_pos ok]
      change some (machine.run 5 (.exec initial (.declare x true (.lit (.bool a)))
        (.next (.ret (t.expr (.one x))) (.scope .halt)))) = _
      rw [Machine.run, declare_step _ first]
      exact congrArg some (return_steps ev)
    | two x y =>
      have distinct : x ≠ y := by simpa [Params.valid] using
        (Bool.and_eq_true_iff.mp valid).2
      have ok : (target (.two x y) t [.bool a.1, .bool a.2]).valid false = true := by
        change (decide ([x, y].Nodup) && true && true) = true
        simp [distinct]
      let initial : Env := Env.bind x true none (.bind y true none (.scope .empty))
      let half : Env := Env.bind x true (some (.bool a.1)) (.bind y true none (.scope .empty))
      have first : initial.init x (.bool a.1) = .ok half := by
        simp [initial, half, Env.init, Env.update]
      have second : half.init y (.bool a.2) = .ok (frame (.two x y) a) := by
        simp [half, frame, Env.init, Env.update, Except.map, distinct]
      refine ⟨9, ?_⟩
      rw [Params.values, start, if_pos ok]
      let rest := Stmt.seq (.declare y true (.lit (.bool a.2))) (.ret (t.expr (.two x y)))
      change some (machine.run 8 (.exec initial (.declare x true (.lit (.bool a.1)))
        (.next rest (.scope .halt)))) = _
      rw [Machine.run, declare_step _ first]
      change some (machine.run 5 (.exec half (.declare y true (.lit (.bool a.2)))
        (.next (.ret (t.expr (.two x y))) (.scope .halt)))) = _
      rw [Machine.run, declare_step _ second]
      exact congrArg some (return_steps ev)
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

/-- Exact source and target traces for all primitive Boolean inputs of
the declared arity. The local machine starts at the call boundary. -/
def Correct (bytes : List UInt8) (entry : String) (p : Params) (t : Term)
    (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, p, t) ∧ ∀ a : p.Input,
    (∀ xs, ByteTrace bytes entry p a xs ↔
      xs = [.initialized, .resolved entry, .normal (t.eval (p.pair a))]) ∧
    (∀ ys, Local.Observes (f (p.values a)) ys ↔
      ys = [.returned (.bool (t.eval (p.pair a)))])

theorem certify {bytes entry p t} {f : List Value → Stmt}
    (parsed : parse bytes = some (entry, p, t)) (body : f = target p t) :
    Correct bytes entry p t f := by
  subst f
  have grammar := parse_sound parsed
  obtain ⟨_, _, _, valid, _, _, bound⟩ := parse_sound parsed
  exact ⟨parsed, fun a => ⟨byte_trace grammar a, local_trace valid bound a⟩⟩

theorem Correct.grammar {bytes entry p t f} (h : Correct bytes entry p t f) :
    Parses bytes entry p t := parse_sound h.1

theorem Correct.call {bytes entry p t f} (h : Correct bytes entry p t f) (a : p.Input)
    (b : Bool) : ByteTrace bytes entry p a [.initialized, .resolved entry, .normal b] ↔
      Local.Observes (f (p.values a)) [.returned (.bool b)] := by
  rw [(h.2 a).1, (h.2 a).2]
  simp

-- Both rank and grouping affect Boolean results. The parser also
-- distinguishes a longer identifier from a keyword or a shorter binder.
set_option maxRecDepth 4096 in
example : Correct "export function gate(x, xx){return !x || xx &&\nfalse;}".toUTF8.data.toList
    "gate" (.two "x" "xx") (.disj (.neg .first) (.conj .second (.lit false)))
    (fun args =>
      .seq (.declare "x" true (.lit (args[0]?.getD .undefined)))
        (.seq (.declare "xx" true (.lit (args[1]?.getD .undefined)))
          (.ret (.orElse (.negated (.read "x")) (.andThen (.read "xx") (.lit (.bool false))))))) :=
  certify (by decide) rfl

set_option maxRecDepth 4096 in
example : parse "\texport function $f_1(trueX){return!!(trueX||true);}\n".toUTF8.data.toList =
    some ("$f_1", .one "trueX", .neg (.neg (.disj .first (.lit true)))) := by decide

example : parse "export function f(a){return\r\n!a;}".toUTF8.data.toList = none := by decide
example : parse "export function f(a,a){return a;}".toUTF8.data.toList = none := by decide
example : parse "export function f(a){return true||b;}".toUTF8.data.toList = none := by decide
example : parse "export function f(a){return a & & true;}".toUTF8.data.toList = none := by decide

end Lemma.Source.Local.BooleanExpr
