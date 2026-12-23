import Lemma.Source.Local.Predicate

/-!
Bind a strict module's two identifier parameters in Lean. The arithmetic
and comparison readers work with positional names a and b. A separate
renaming proof connects those names to the actual generated local cells.
-/
namespace Lemma.Source.Local.Named

private def wordChar (c : Char) := c.isAlphanum || c == '$' || c == '_'

private def word (xs : List Char) : String × List Char :=
  let (name, rest) := (Infix.trim xs).span wordChar
  (String.mk name, rest)

/-- Recover all three names directly from the source. Reading whole words
rejects a missing separator, including cases such as returnx. Keep the
whitespace after return so the existing reader can enforce the line rule. -/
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
  guard (Infix.validName entry && Infix.validName x && Infix.validName y)
  return (entry, x, y, xs)

/-- Preserve the entire numeral for the arithmetic grammar to check.
A parameter named n cannot capture a BigInt suffix. All other words must
resolve to one of the two binders, including literal occurrences of a or b. -/
private def bindWord (x y : String) (c : Char) (tail : List Char) : Option (List Char) :=
  if c.isDigit then some (c :: tail)
  else if c :: tail = x.toList then some ['a']
  else if c :: tail = y.toList then some ['b']
  else none

private def scan (x y : String) : Nat → List Char → Option (List Char)
  | _, [] => some []
  | 0, _ :: _ => none
  | k + 1, c :: xs => do
    if wordChar c then
      let out ← bindWord x y c (xs.takeWhile wordChar)
      return out ++ (← scan x y k (xs.dropWhile wordChar))
    else
      return c :: (← scan x y k xs)

/-- A binding witness consumes maximal word tokens and keeps punctuation
and whitespace verbatim, including all line breaks. -/
inductive Binds (x y : String) : List Char → List Char → Prop where
  | nil : Binds x y [] []
  | punctuation {c xs ys} (separator : wordChar c = false) (tail : Binds x y xs ys) :
      Binds x y (c :: xs) (c :: ys)
  | token {c xs out ys} (starts : wordChar c = true)
      (resolved : bindWord x y c (xs.takeWhile wordChar) = some out)
      (tail : Binds x y (xs.dropWhile wordChar) ys) :
      Binds x y (c :: xs) (out ++ ys)

private theorem scan_sound {x y : String} {xs ys} (fuel : Nat)
    (h : scan x y fuel xs = some ys) : Binds x y xs ys := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases h; exact .nil
    | cons => contradiction
  | succ k ih =>
    cases xs with
    | nil => cases h; exact .nil
    | cons c xs =>
      cases hc : wordChar c with
      | false =>
        simp only [scan, hc, bind, Option.bind_eq_some, if_true, Bool.false_eq_true, if_false] at h
        obtain ⟨out, ht, h⟩ := h
        cases h
        exact .punctuation hc (ih ht)
      | true =>
        simp only [scan, hc, bind, Option.bind_eq_some, if_true, Bool.false_eq_true, if_false] at h
        obtain ⟨out, hr, tail, ht, h⟩ := h
        cases h
        exact .token hc hr (ih ht)

private theorem scan_complete {x y : String} {xs ys} (h : Binds x y xs ys)
    (fuel : Nat) (bound : xs.length ≤ fuel) : scan x y fuel xs = some ys := by
  induction h generalizing fuel with
  | nil => cases fuel <;> rfl
  | punctuation sep _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ n => simp [scan, sep, ih n (Nat.le_of_succ_le_succ bound)]
  | @token c xs out ys starts resolved _ ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      have eq := congrArg List.length (List.takeWhile_append_dropWhile (p := wordChar) (l := xs))
      rw [List.length_append] at eq
      simp only [List.length_cons] at bound
      simp [scan, starts, resolved, ih n (by omega)]

def Resolves (bytes : List UInt8) (entry x y : String) (body : List Char) : Prop :=
  ∃ xs, header bytes = some (entry, x, y, xs) ∧ x ≠ y ∧ Binds x y xs body

theorem Resolves.unique {bytes entry x y u v left right}
    (h : Resolves bytes entry x y left) (g : Resolves bytes entry u v right) :
    x = u ∧ y = v ∧ left = right := by
  obtain ⟨xs, hx, _, hl⟩ := h
  obtain ⟨ys, hy, _, hr⟩ := g
  cases Option.some.inj (hx.symm.trans hy)
  exact ⟨rfl, rfl, Option.some.inj
    ((scan_complete hl _ (Nat.le_refl _)).symm.trans (scan_complete hr _ (Nat.le_refl _)))⟩

/-- After binding, only the names and header layout have changed.
Whitespace after return is retained to preserve automatic semicolon insertion. -/
def positional (entry : String) (body : List Char) : List UInt8 :=
  ("export function " ++ entry ++ "(a,b){return " ++ String.mk body).toUTF8.data.toList

private def parseWith (reader : List UInt8 → String → Option α) (bytes : List UInt8) :
    Option (String × String × String × α) := do
  let (entry, x, y, xs) ← header bytes
  guard (x ≠ y)
  let body ← scan x y xs.length xs
  let t ← reader (positional entry body) entry
  return (entry, x, y, t)

private theorem parse_iff {reader : List UInt8 → String → Option α}
    {bytes entry x y t} :
    parseWith reader bytes = some (entry, x, y, t) ↔
      ∃ body, Resolves bytes entry x y body ∧ reader (positional entry body) entry = some t := by
  simp only [parseWith, bind, Option.bind_eq_some]
  constructor
  · rintro ⟨⟨e, u, v, xs⟩, hh, witness, guardOk, body, scanned, tree, ht, result⟩
    cases result
    have ne : u ≠ v := by
      intro eq
      simp [guard, eq] at guardOk
    exact ⟨body, ⟨xs, hh, ne, scan_sound _ scanned⟩, ht⟩
  · rintro ⟨body, ⟨xs, hh, ne, bound⟩, ht⟩
    exact ⟨⟨entry, x, y, xs⟩, hh, (), by simp [guard, ne], body,
      scan_complete bound _ (Nat.le_refl _), t, ht, rfl⟩

private def returning (x y : String) (e : Expr) (args : List Value) : Stmt :=
  .seq (.declare x true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare y true (.lit (args[1]?.getD .undefined))) (.ret e))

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

private theorem returning_trace {x y : String} (distinct : x ≠ y)
    (e : Expr) (a : BigInt.Args) (ys : List Local.Event) :
    Local.Observes (returning x y e [.bigint a.first, .bigint a.second]) ys ↔
      ys = [event (e.eval (frame x y a))] := by
  have valid : (returning x y e [.bigint a.first, .bigint a.second]).valid false = true := by
    change (decide ([x, y].Nodup) && true && true) = true
    simp [distinct]
  let initial : Env := Env.bind x true none (.bind y true none (.scope .empty))
  let half : Env := Env.bind x true (some (.bigint a.first)) (.bind y true none (.scope .empty))
  have first : initial.init x (.bigint a.first) = .ok half := by
    simp [initial, half, Env.init, Env.update]
  have second : half.init y (.bigint a.second) = .ok (frame x y a) := by
    simp [half, frame, Env.init, Env.update, Except.map, distinct]
  have h : Local.Observes (returning x y e [.bigint a.first, .bigint a.second])
      [event (e.eval (frame x y a))] := by
    apply (observes_iff ..).mpr
    refine ⟨9, ?_⟩
    rw [start, if_pos valid]
    let rest := Stmt.seq (.declare y true (.lit (.bigint a.second))) (.ret e)
    change some (machine.run 8 (.exec initial (.declare x true (.lit (.bigint a.first)))
      (.next rest (.scope .halt)))) = _
    rw [Machine.run, declare_step _ first]
    change some (machine.run 5 (.exec half (.declare y true (.lit (.bigint a.second)))
      (.next (.ret e) (.scope .halt)))) = _
    rw [Machine.run, declare_step _ second]
    change some (machine.run 3 (.exec (frame x y a) (.ret e) (.scope .halt))) = _
    have edge : machine.step (.exec (frame x y a) (.ret e) (.scope .halt)) =
        some ([], match e.eval (frame x y a) with
          | .ok v => .unwind (frame x y a) (.returned v) (.scope .halt)
          | .error f => .unwind (frame x y a) (.thrown f) (.scope .halt)) := rfl
    rw [Machine.run, edge]
    cases e.eval (frame x y a) <;> rfl
  exact ⟨fun he => he.unique h, fun he => he.symm ▸ h⟩

/-- Only expressions proven to read the two formal cells are renamed. -/
private inductive Closed : Expr → Prop where
  | first : Closed (.read "a")
  | second : Closed (.read "b")
  | lit (v) : Closed (.lit v)
  | bin {op l r} (left : Closed l) (right : Closed r) : Closed (.bin op l r)
  | negated {e} (h : Closed e) : Closed (.negated e)
  | choose {g y n} (test : Closed g) (yes : Closed y) (no : Closed n) :
      Closed (.choose g y n)

private theorem closed_term (t : BigInt.Term) : Closed (term t) := by
  induction t with
  | first => exact .first
  | second => exact .second
  | lit => exact .lit _
  | binary _ _ _ hl hr => exact .bin hl hr

private theorem closed_body (body : Predicate.Body) : Closed body.expr := by
  cases body with
  | compare op l r =>
    cases op <;> first
      | exact .bin (closed_term l) (closed_term r)
      | exact .negated (.bin (closed_term l) (closed_term r))
  | choose op l r y n =>
    apply Closed.choose _ (closed_term y) (closed_term n)
    cases op <;> first
      | exact .bin (closed_term l) (closed_term r)
      | exact .negated (.bin (closed_term l) (closed_term r))

private def rename (x y : String) : Expr → Expr
  | .read "a" => .read x
  | .read "b" => .read y
  | .bin op l r => .bin op (rename x y l) (rename x y r)
  | .negated e => .negated (rename x y e)
  | .choose g t f => .choose (rename x y g) (rename x y t) (rename x y f)
  | e => e

private theorem rename_eval {x y : String} (distinct : x ≠ y) (a : BigInt.Args)
    {e : Expr} (closed : Closed e) :
    (rename x y e).eval (frame x y a) = e.eval (frame "a" "b" a) := by
  induction closed with
  | first | second => simp [rename, Expr.eval, frame, Env.read, distinct]
  | lit => rfl
  | bin _ _ hl hr => rw [rename, Expr.eval, Expr.eval, hl, hr]
  | negated _ he => rw [rename, Expr.eval, Expr.eval, he]
  | choose _ _ _ hg hy hn => rw [rename, Expr.eval, Expr.eval, hg, hy, hn]

private theorem rename_trace {x y : String} (distinct : x ≠ y) (a : BigInt.Args)
    {e : Expr} (closed : Closed e) (ys : List Local.Event) :
    Local.Observes (returning x y (rename x y e) [.bigint a.first, .bigint a.second]) ys ↔
      Local.Observes (returning "a" "b" e [.bigint a.first, .bigint a.second]) ys := by
  rw [returning_trace distinct, returning_trace (by decide : "a" ≠ "b"),
    rename_eval distinct a closed]

/-- The source trace is indexed by the original bytes and the exported
name. Positional arithmetic starts only after resolving both binders. -/
private def resolvedTrace
    (trace : List UInt8 → String → BigInt.Args → List α → Prop)
    (bytes : List UInt8) (entry : String) (a : BigInt.Args) (xs : List α) : Prop :=
  ∃ x y body, Resolves bytes entry x y body ∧ trace (positional entry body) entry a xs

private theorem resolved_iff {bytes entry x y body} (bound : Resolves bytes entry x y body)
    (trace : List UInt8 → String → BigInt.Args → List α → Prop)
    (a : BigInt.Args) (xs : List α) :
    resolvedTrace trace bytes entry a xs ↔ trace (positional entry body) entry a xs := by
  constructor
  · rintro ⟨u, v, other, h, observed⟩
    obtain ⟨rfl, rfl, rfl⟩ := bound.unique h
    exact observed
  · exact fun observed => ⟨x, y, body, bound, observed⟩

private theorem Resolves.distinct {bytes entry x y body}
    (bound : Resolves bytes entry x y body) : x ≠ y := by
  obtain ⟨_, _, h, _⟩ := bound
  exact h

def parse := parseWith Infix.parse

def ByteTrace := resolvedTrace Infix.ByteTrace

def target (x y : String) (t : BigInt.Term) := returning x y (rename x y (term t))

def Correct (bytes : List UInt8) (entry x y : String) (t : BigInt.Term)
    (f : List Value → Stmt) : Prop :=
  parse bytes = some (entry, x, y, t) ∧ ∀ a : BigInt.Args,
    (∀ xs, ByteTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, BigInt.outcome (t.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [bigIntEvent (t.eval a)])

theorem certify {bytes entry x y t f} (parsed : parse bytes = some (entry, x, y, t))
    (generated : f = target x y t) : Correct bytes entry x y t f := by
  subst f
  obtain ⟨body, bound, tree⟩ := (parse_iff (reader := Infix.parse)).mp parsed
  refine ⟨parsed, fun a => ⟨fun xs => ?_, fun ys => ?_⟩⟩
  · exact (resolved_iff bound Infix.ByteTrace a xs).trans (Infix.byte_trace tree a xs)
  · exact (rename_trace bound.distinct a (closed_term t) ys).trans (Formula.local_trace t a ys)

theorem Correct.grammar {bytes entry x y t f} (h : Correct bytes entry x y t f) :
    ∃ body, Resolves bytes entry x y body ∧ Infix.Parses (positional entry body) entry t := by
  obtain ⟨body, bound, parsed⟩ := (parse_iff (reader := Infix.parse)).mp h.1
  exact ⟨body, bound, Infix.parse_sound parsed⟩

theorem Correct.call {bytes entry x y t f} (h : Correct bytes entry x y t f)
    (a : BigInt.Args) (r : Except Unit Int) :
    ByteTrace bytes entry a [.initialized, .resolved entry, BigInt.outcome r] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [bigIntEvent r] := by
  rw [(h.2 a).1, (h.2 a).2]
  cases r <;> cases t.eval a <;> simp [BigInt.outcome, bigIntEvent]

def parsePredicate := parseWith Predicate.parse

def PredicateTrace := resolvedTrace Predicate.ByteTrace

def predicateTarget (x y : String) (b : Predicate.Body) := returning x y (rename x y b.expr)

def PredicateCorrect (bytes : List UInt8) (entry x y : String) (b : Predicate.Body)
    (f : List Value → Stmt) : Prop :=
  parsePredicate bytes = some (entry, x, y, b) ∧ ∀ a : BigInt.Args,
    (∀ xs, PredicateTrace bytes entry a xs ↔
      xs = [.initialized, .resolved entry, .completed (b.eval a)]) ∧
    (∀ ys, Local.Observes (f [.bigint a.first, .bigint a.second]) ys ↔
      ys = [(b.eval a).localEvent])

theorem certifyPredicate {bytes entry x y b f}
    (parsed : parsePredicate bytes = some (entry, x, y, b))
    (generated : f = predicateTarget x y b) : PredicateCorrect bytes entry x y b f := by
  subst f
  obtain ⟨body, bound, tree⟩ := (parse_iff (reader := Predicate.parse)).mp parsed
  refine ⟨parsed, fun a => ⟨fun xs => ?_, fun ys => ?_⟩⟩
  · exact (resolved_iff bound Predicate.ByteTrace a xs).trans (Predicate.byte_trace tree a xs)
  · exact (rename_trace bound.distinct a (closed_body b) ys).trans (Predicate.local_trace b a ys)

theorem PredicateCorrect.grammar {bytes entry x y b f} (h : PredicateCorrect bytes entry x y b f) :
    ∃ body, Resolves bytes entry x y body ∧ Predicate.Parses (positional entry body) entry b := by
  obtain ⟨body, bound, parsed⟩ := (parse_iff (reader := Predicate.parse)).mp h.1
  exact ⟨body, bound, Predicate.parse_sound parsed⟩

theorem PredicateCorrect.call {bytes entry x y b f} (h : PredicateCorrect bytes entry x y b f)
    (a : BigInt.Args) (v : Predicate.Outcome) :
    PredicateTrace bytes entry a [.initialized, .resolved entry, .completed v] ↔
      Local.Observes (f [.bigint a.first, .bigint a.second]) [v.localEvent] := by
  rw [(h.2 a).1, (h.2 a).2]
  obtain ⟨body, _, parsed⟩ := (parse_iff (reader := Predicate.parse)).mp h.1
  have original := Predicate.certify parsed rfl
  have transfer := original.call a v
  rw [(original.2 a).1, (original.2 a).2] at transfer
  exact transfer

-- The two identifiers share a prefix, and n is also a literal suffix.
set_option maxRecDepth 4096 in
example : parse "export function scale(n,n2){return n2-n*2n;}".toUTF8.data.toList =
    some ("scale", "n", "n2", .binary .sub .second (.binary .mul .first (.lit 2))) := by
  decide

-- Swapping the spelling of the positional names must swap their uses.
set_option maxRecDepth 4096 in
example : parse "export function diff(b,a){return a-b;}".toUTF8.data.toList =
    some ("diff", "b", "a", .binary .sub .second .first) := by decide

example : parse "export function f(x,x){return x;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x,y){return a+y;}".toUTF8.data.toList = none := by decide
example : parse "export function f(x,y){return\nx+y;}".toUTF8.data.toList = none := by decide

end Lemma.Source.Local.Named
