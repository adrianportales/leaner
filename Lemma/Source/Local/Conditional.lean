import Lemma.Source.Local.Arithmetic
import Lemma.Source.Local.Equality
import Lemma.Source.Local.Unary

/-!
A strict export with one return expression over one or two primitive
parameters. The independently checked grammar includes arithmetic,
comparisons, logical negation, short-circuit operators and conditionals.
Evaluation is relative to the primitive model in Arithmetic and the
ordinary global bindings for undefined, NaN and Infinity. Local references
take priority over globals. Objects, symbols and effects are outside this
fragment.
-/
namespace Lemma.Source.Local.Conditional

inductive Op where
  | mul | div | rem | add | sub
  | lt | le | gt | ge | eq | ne | strictEq | strictNe
  | andThen | orElse | coalesce
  deriving Repr, DecidableEq

/-- Raw Number leaves hold decimal naturals. The checked witness holds
their binary64 representations. -/
inductive Tree (encoded : Bool) where
  | first | second | undefined | null | nan | infinity
  | bool (b : Bool)
  | number (n : Nat)
  | bigint (n : Nat)
  | negated (t : Tree encoded)
  | binary (op : Op) (l r : Tree encoded)
  | choose (test yes no : Tree encoded)
  deriving Repr, DecidableEq

abbrev SourceTerm := Tree false
abbrev Term := Tree true

def Tree.encode : SourceTerm → Term
  | .first => .first
  | .second => .second
  | .undefined => .undefined
  | .null => .null
  | .nan => .nan
  | .infinity => .infinity
  | .bool b => .bool b
  | .number n => .number (JS.Number.ofNat n).toBits
  | .bigint n => .bigint n
  | .negated t => .negated t.encode
  | .binary op l r => .binary op l.encode r.encode
  | .choose g y n => .choose g.encode y.encode n.encode

def Tree.bound {encoded} (y : Option String) : Tree encoded → Bool
  | .second => y.isSome
  | .negated t => t.bound y
  | .binary _ l r => l.bound y && r.bound y
  | .choose g t e => g.bound y && t.bound y && e.bound y
  | _ => true

theorem Tree.bound_encode (raw : SourceTerm) (y : Option String) :
    raw.encode.bound y = raw.bound y := by
  induction raw <;> simp_all only [Tree.encode, Tree.bound]

structure Names where
  entry : String
  x : String
  y : Option String
  deriving Repr, DecidableEq

private def namePart (c : Char) := c.isAlphanum || c == '_' || c == '$'

private def word (xs : List Char) : String × List Char :=
  let (letters, rest) := (Infix.trim xs).span namePart
  (String.mk letters, rest)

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

def header (bytes : List UInt8) : Option (Names × List Char) := do
  guard (bytes.all (· < 128))
  let (kw, xs) := word (bytes.map fun b => Char.ofNat b.toNat)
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
  -- A line terminator here would trigger automatic semicolon insertion.
  return (⟨entry, x, y⟩, xs.dropWhile fun c => c == ' ' || c == '\t')

private def constant (token : List Char) : Option SourceTerm := do
  match String.mk token with
  | "undefined" => return .undefined
  | "null" => return .null
  | "NaN" => return .nan
  | "Infinity" => return .infinity
  | "true" => return .bool true
  | "false" => return .bool false
  | _ => match Infix.literal token with
    | some (n, []) => return .bigint n
    | _ => return .number (← Arithmetic.decimal token)

/-- Resolve a maximal word at a use site. A free reference to the export
itself would denote a function, even when its name is a global constant. -/
def resolve (names : Names) (token : List Char) : Option SourceTerm :=
  let id := String.mk token
  if id = names.x then some .first
  else if some id = names.y then some .second
  else if id = names.entry then none
  else constant token

/-- No constant leaf can hide a parameter or the function binding. -/
theorem unshadowed {names token t} (read : resolve names token = some t)
    (first : t ≠ .first) (second : t ≠ .second) :
    String.mk token ≠ names.x ∧ some (String.mk token) ≠ names.y ∧
    String.mk token ≠ names.entry ∧ constant token = some t := by
  simp only [resolve] at read
  split at read
  · cases read
    exact False.elim (first rfl)
  split at read
  · cases read
    exact False.elim (second rfl)
  split at read
  · cases read
  exact ⟨by assumption, by assumption, by assumption, read⟩

theorem number_token {names token n} (read : resolve names token = some (.number n)) :
    Arithmetic.decimal token = some n := by
  have h := (unshadowed read (by intro eq; cases eq) (by intro eq; cases eq)).2.2.2
  unfold constant at h
  split at h <;> try cases h
  split at h
  · cases h
  · simp only [bind, Option.bind_eq_some] at h
    obtain ⟨_, digits, h⟩ := h
    cases h
    exact digits

inductive Token where
  | word (letters : List Char)
  | bang | openGroup | closeGroup | question | colon
  | op (value : Op)
  deriving Repr, DecidableEq

private def symbol : List Char → Option (Token × List Char)
  | '=' :: '=' :: '=' :: xs => some (.op .strictEq, xs)
  | '!' :: '=' :: '=' :: xs => some (.op .strictNe, xs)
  | '=' :: '=' :: xs => some (.op .eq, xs)
  | '!' :: '=' :: xs => some (.op .ne, xs)
  | '<' :: '=' :: xs => some (.op .le, xs)
  | '>' :: '=' :: xs => some (.op .ge, xs)
  | '&' :: '&' :: xs => some (.op .andThen, xs)
  | '|' :: '|' :: xs => some (.op .orElse, xs)
  | '?' :: '?' :: xs => some (.op .coalesce, xs)
  | '!' :: xs => some (.bang, xs)
  | '(' :: xs => some (.openGroup, xs)
  | ')' :: xs => some (.closeGroup, xs)
  | '?' :: xs => some (.question, xs)
  | ':' :: xs => some (.colon, xs)
  | '<' :: xs => some (.op .lt, xs)
  | '>' :: xs => some (.op .gt, xs)
  | '+' :: xs => some (.op .add, xs)
  | '-' :: xs => some (.op .sub, xs)
  | '*' :: xs => some (.op .mul, xs)
  | '/' :: xs => some (.op .div, xs)
  | '%' :: xs => some (.op .rem, xs)
  | _ => none

/-- Single-character operators must not eat the start of a longer
operator. For example, `x!==y` uses strict inequality. Tokens with no
grammar production, including doubled arithmetic signs, cannot complete. -/
private def nextToken (xs : List Char) : Option (Token × List Char) :=
  match xs.span namePart with
  | ([], _) => symbol xs
  | (token, rest) => some (.word token, rest)

private def lex : Nat → List Char → Option (List Token)
  | 0, _ => none
  | _ + 1, ';' :: xs => if Infix.complete (';' :: xs) then some [] else none
  | n + 1, xs => do
    let (token, rest) ← nextToken xs
    return token :: (← lex n (Infix.trim rest))

def tokens (xs : List Char) : Option (List Token) := lex (xs.length + 1) xs

private inductive Mode where
  | clear | logical | nullish

/-- In a single short-circuit expression, ?? and && or || cannot mix.
Each conditional arm begins a new expression. Parentheses suspend and
restore the enclosing mode, including across nested conditionals. -/
private def modes : List Token → Mode → List Mode → Bool
  | [], _, stack => stack.isEmpty
  | .openGroup :: ts, mode, stack => modes ts .clear (mode :: stack)
  | .closeGroup :: ts, _, outer :: stack => modes ts outer stack
  | .closeGroup :: _, _, [] => false
  | .question :: ts, _, stack | .colon :: ts, _, stack => modes ts .clear stack
  | .op .coalesce :: _, .logical, _ => false
  | .op .coalesce :: ts, _, stack => modes ts .nullish stack
  | .op .andThen :: _, .nullish, _ | .op .orElse :: _, .nullish, _ => false
  | .op .andThen :: ts, _, stack | .op .orElse :: ts, _, stack => modes ts .logical stack
  | _ :: ts, mode, stack => modes ts mode stack

def unmixed (ts : List Token) : Bool := modes ts .clear []

inductive Layer where
  | product | sum | ordering | equality | conjunction | disjunction | nullish
  deriving Repr, DecidableEq

def Op.layer : Op → Layer
  | .mul | .div | .rem => .product
  | .add | .sub => .sum
  | .lt | .le | .gt | .ge => .ordering
  | .eq | .ne | .strictEq | .strictNe => .equality
  | .andThen => .conjunction
  | .orElse => .disjunction
  | .coalesce => .nullish

inductive Stage where
  | unary
  | chain (layer : Layer)
  | more (layer : Layer) (left : SourceTerm)
  | expr

def Layer.operand : Layer → Stage
  | .product => .unary
  | .sum => .chain .product
  | .ordering => .chain .sum
  | .equality => .chain .ordering
  | .conjunction => .chain .equality
  | .disjunction => .chain .conjunction
  | .nullish => .chain .disjunction

private def nextOp (p : Layer) : List Token → Option (Op × List Token)
  | .op op :: ts => if op.layer = p then some (op, ts) else none
  | _ => none

private def question : List Token → Option (List Token)
  | .question :: ts => some ts
  | _ => none

/-- A complete grammar derivation records both the starting stream and
the exact suffix left to consume. Each binary layer is a left fold whose
right operands use the next tighter layer. Both arms of ?: are complete
expressions. Neither the reader nor its depth limit occurs in the rules. -/
inductive Derives (names : Names) : Stage → List Token → SourceTerm → List Token → Prop where
  | atom {letters t rest} (h : resolve names letters = some t) :
      Derives names .unary (.word letters :: rest) t rest
  | neg {ts t rest} (arg : Derives names .unary ts t rest) :
      Derives names .unary (.bang :: ts) (.negated t) rest
  | group {ts t rest} (inside : Derives names .expr ts t (.closeGroup :: rest)) :
      Derives names .unary (.openGroup :: ts) t rest
  | chain {p : Layer} {ts left mid t rest} (first : Derives names p.operand ts left mid)
      (tail : Derives names (.more p left) mid t rest) : Derives names (.chain p) ts t rest
  | stop {p left ts} (done : nextOp p ts = none) : Derives names (.more p left) ts left ts
  | more {p left ts op after right mid t rest}
      (token : nextOp p ts = some (op, after)) (operand : Derives names p.operand after right mid)
      (tail : Derives names (.more p (.binary op left right)) mid t rest) :
      Derives names (.more p left) ts t rest
  | plain {ts t rest} (test : Derives names (.chain .nullish) ts t rest)
      (done : question rest = none) : Derives names .expr ts t rest
  | choose {ts g mid yes y after n rest}
      (test : Derives names (.chain .nullish) ts g mid) (q : question mid = some yes)
      (thenArm : Derives names .expr yes y (.colon :: after))
      (elseArm : Derives names .expr after n rest) :
      Derives names .expr ts (.choose g y n) rest

theorem Derives.unique {names p ts t u rest tail} (h : Derives names p ts t rest)
    (other : Derives names p ts u tail) : t = u ∧ rest = tail := by
  induction h generalizing u tail with
  | atom h =>
    cases other with
    | atom g => exact ⟨Option.some.inj (h.symm.trans g), rfl⟩
  | neg _ ih =>
    cases other with
    | neg g =>
      obtain ⟨rfl, rfl⟩ := ih g
      exact ⟨rfl, rfl⟩
  | group _ ih =>
    cases other with
    | group g =>
      obtain ⟨rfl, eq⟩ := ih g
      exact ⟨rfl, (List.cons.inj eq).2⟩
  | chain _ _ il ir =>
    cases other with
    | chain first more =>
      obtain ⟨rfl, rfl⟩ := il first
      exact ir more
  | stop done =>
    cases other with
    | stop => exact ⟨rfl, rfl⟩
    | more token _ _ => cases done.symm.trans token
  | more tok _ _ io it =>
    cases other with
    | stop done => cases done.symm.trans tok
    | more token operand more =>
      cases Option.some.inj (tok.symm.trans token)
      obtain ⟨rfl, rfl⟩ := io operand
      exact it more
  | plain _ done ih =>
    cases other with
    | plain test _ => exact ih test
    | choose test q _ _ =>
      obtain ⟨rfl, rfl⟩ := ih test
      cases done.symm.trans q
  | choose _ q _ _ ig iy ino =>
    cases other with
    | plain test done =>
      obtain ⟨rfl, rfl⟩ := ig test
      cases done.symm.trans q
    | choose test qq yes no =>
      obtain ⟨rfl, rfl⟩ := ig test
      cases Option.some.inj (q.symm.trans qq)
      obtain ⟨rfl, eq⟩ := iy yes
      cases (List.cons.inj eq).2
      obtain ⟨rfl, rfl⟩ := ino no
      exact ⟨rfl, rfl⟩

private abbrev Reader := List Token → Option (SourceTerm × List Token)

private def unary (names : Names) (inside : Reader) : Nat → Reader
  | 0 => fun _ => none
  | n + 1 => fun xs => match xs with
    | .word letters :: rest => do return (← resolve names letters, rest)
    | .bang :: ts => do
      let (t, rest) ← unary names inside n ts
      return (.negated t, rest)
    | .openGroup :: ts => do
      let (t, .closeGroup :: rest) ← inside ts | none
      return (t, rest)
    | _ => none

private def extend (p : Layer) (next : Reader) : Nat → SourceTerm → Reader
  | 0, _, _ => none
  | n + 1, left, ts => do
    match nextOp p ts with
    | none => return (left, ts)
    | some (op, after) =>
      let (right, rest) ← next after
      extend p next n (.binary op left right) rest

private def chain (p : Layer) (n : Nat) (next : Reader) : Reader := fun ts => do
  let (left, rest) ← next ts
  extend p next n left rest

private def conditional (inside test : Reader) : Reader := fun ts => do
  let (g, mid) ← test ts
  match question mid with
  | none => return (g, mid)
  | some yes =>
    let (y, .colon :: after) ← inside yes | none
    let (n, rest) ← inside after
    return (.choose g y n, rest)

/-- The token count bounds the nesting of groups, conditionals and
unary operators as well as the length of any one infix chain. -/
def expression (names : Names) : Nat → Reader
  | 0 => fun _ => none
  | n + 1 =>
    let inner := expression names n
    let k := n + 1
    let product := chain .product k (unary names inner k)
    let sum := chain .sum k product
    let rel := chain .ordering k sum
    let eq := chain .equality k rel
    let ands := chain .conjunction k eq
    let ors := chain .disjunction k ands
    conditional inner (chain .nullish k ors)

private def Sound (names : Names) (p : Stage) (read : Reader) : Prop :=
  ∀ {ts t rest}, read ts = some (t, rest) → Derives names p ts t rest

private theorem unary_sound {names inside} (ih : Sound names .expr inside) (n : Nat) :
    Sound names .unary (unary names inside n) := by
  induction n with
  | zero => intro ts t rest h; cases h
  | succ n step =>
    intro ts t rest h
    simp only [unary] at h
    split at h
    · simp only [bind, Option.bind_eq_some] at h
      obtain ⟨_, read, h⟩ := h
      cases h
      exact .atom read
    · simp only [bind, Option.bind_eq_some] at h
      obtain ⟨⟨_, _⟩, read, h⟩ := h
      cases h
      exact .neg (step read)
    · simp only [bind, Option.bind_eq_some] at h
      obtain ⟨⟨_, tail⟩, read, h⟩ := h
      split at h
      · rename_i eq
        cases eq
        cases h
        exact .group (ih read)
      · cases h
    · cases h

private theorem extend_sound {names next} {p : Layer} (operand : Sound names p.operand next)
    (n : Nat) (left : SourceTerm) : Sound names (.more p left) (extend p next n left) := by
  induction n generalizing left with
  | zero => intro ts t rest h; cases h
  | succ n step =>
    intro ts t rest h
    rw [extend] at h
    split at h
    · cases h
      exact .stop (by assumption)
    · simp only [bind, Option.bind_eq_some] at h
      obtain ⟨⟨_, _⟩, read, h⟩ := h
      exact .more (by assumption) (operand read) (step _ h)

private theorem chain_sound {names next} (p : Layer) (n : Nat)
    (operand : Sound names p.operand next) : Sound names (.chain p) (chain p n next) := by
  intro ts t rest h
  simp only [chain, bind, Option.bind_eq_some] at h
  obtain ⟨⟨_, _⟩, left, h⟩ := h
  exact .chain (operand left) (extend_sound operand _ _ h)

private theorem conditional_sound {names inside test} (ih : Sound names .expr inside)
    (guard : Sound names (.chain .nullish) test) :
    Sound names .expr (conditional inside test) := by
  intro ts t rest h
  simp only [conditional, bind, Option.bind_eq_some] at h
  obtain ⟨⟨g, mid⟩, test, h⟩ := h
  split at h
  · cases h
    exact .plain (guard test) (by assumption)
  · rename_i q
    simp only [Option.bind_eq_some] at h
    obtain ⟨⟨_, tail⟩, y, h⟩ := h
    split at h
    · rename_i eq
      cases eq
      simp only [Option.bind_eq_some] at h
      obtain ⟨⟨_, _⟩, n, h⟩ := h
      cases h
      exact .choose (guard test) q (ih y) (ih n)
    · cases h

theorem expression_sound (names : Names) (fuel : Nat) :
    Sound names .expr (expression names fuel) := by
  induction fuel with
  | zero => intro ts t rest h; cases h
  | succ n ih =>
    exact conditional_sound ih (chain_sound .nullish _ (chain_sound .disjunction _
      (chain_sound .conjunction _ (chain_sound .equality _ (chain_sound .ordering _
        (chain_sound .sum _ (chain_sound .product _ (unary_sound ih _))))))))

def parse (bytes : List UInt8) : Option (String × String × Option String × Term) := do
  let (names, xs) ← header bytes
  guard (some names.x ≠ names.y)
  let ts ← tokens xs
  guard (unmixed ts)
  let (t, rest) ← expression names (ts.length + 1) ts
  if rest.isEmpty && t.bound names.y then some (names.entry, names.x, names.y, t.encode) else none

def Parses (bytes : List UInt8) (entry x : String) (y : Option String) (raw : SourceTerm) : Prop :=
  ∃ xs ts, header bytes = some (⟨entry, x, y⟩, xs) ∧ some x ≠ y ∧
    tokens xs = some ts ∧ unmixed ts ∧ Derives ⟨entry, x, y⟩ .expr ts raw [] ∧ raw.bound y

theorem parse_sound {bytes entry x y t} (h : parse bytes = some (entry, x, y, t)) :
    ∃ raw, Parses bytes entry x y raw ∧ raw.encode = t := by
  simp only [parse, bind, Option.bind_eq_some] at h
  obtain ⟨⟨names, xs⟩, hh, _, valid, ts, lexed, _, legal, ⟨raw, rest⟩, tree, h⟩ := h
  have distinct : some names.x ≠ names.y := by
    intro eq
    simp [guard, eq] at valid
  have mode : unmixed ts = true := by
    cases eq : unmixed ts with
    | false => simp [guard, eq] at legal
    | true => rfl
  split at h
  · rename_i done
    cases h
    obtain ⟨complete, bound⟩ := Bool.and_eq_true_iff.mp done
    cases rest with
    | nil => exact ⟨_, ⟨_, _, hh, distinct, lexed, mode, expression_sound _ _ tree, bound⟩, rfl⟩
    | cons => cases complete
  · cases h

theorem Parses.unique {bytes entry x y u v t s} (h : Parses bytes entry x y t)
    (other : Parses bytes entry u v s) : x = u ∧ y = v ∧ t = s := by
  obtain ⟨xs, ts, hx, _, ht, _, left, _⟩ := h
  obtain ⟨ys, us, hy, _, hu, _, right, _⟩ := other
  cases Option.some.inj (hx.symm.trans hy)
  cases Option.some.inj (ht.symm.trans hu)
  exact ⟨rfl, rfl, (left.unique right).1⟩

theorem number_literal {n bits : Nat} (h : Tree.encode (.number n) = .number bits) :
    bits = (JS.Number.ofNat n).toBits ∧ JS.Number.ofBits bits = JS.Number.ofNat n := by
  rw [Tree.encode] at h
  cases h
  exact ⟨rfl, JS.Number.ofBits_toBits _⟩

/-- The source branches on the type-specific truth predicate. Nullishness
does not include the empty string, zero, false or NaN. -/
def truth (v : Value) := decide (Unary.Truthy v)

def nullish : Value → Bool
  | .null | .undefined => true
  | _ => false

theorem truth_eq (v : Value) : truth v = v.truthy := by simp [truth, Unary.truthy_iff]

theorem nullish_eq (v : Value) : nullish v = v.nullish := by cases v <;> rfl

/-- Only a logical operator can return its left operand before the right
operand has been evaluated. The selected value keeps its original tag. -/
def Op.keep (op : Op) (v : Value) : Bool :=
  match op with
  | .andThen => !truth v
  | .orElse => truth v
  | .coalesce => !nullish v
  | _ => false

private def numeric : Value → Int ⊕ JS.Number
  | .bigint n => .inl n
  | .number x => .inr x
  | .string s => .inr (StringNumeric.toNumber s)
  | .null => .inr .zero
  | .undefined => .inr .nan
  | .bool b => .inr (if b then .ofNat 1 else .zero)

open JS.Number in
/-- Mixed comparison scales the integer to units of 2⁻¹⁰⁷⁴, avoiding
the rounding of a large BigInt to the nearest representable Number. -/
private def numericLess : Int ⊕ JS.Number → Int ⊕ JS.Number → Option Bool
  | .inr .nan, _ | _, .inr .nan => none
  | .inr x, .inr y => some (x.lt y)
  | .inl x, .inl y => some (decide (x < y))
  | .inr (.infinity sign), .inl _ => some sign
  | .inl _, .inr (.infinity sign) => some (!sign)
  | .inr (.finite sign m), .inl i =>
    some (decide (signed sign (units m.val) < i * (scale : Int)))
  | .inl i, .inr (.finite sign m) =>
    some (decide (i * (scale : Int) < signed sign (units m.val)))

def less : Value → Value → Option Bool
  | .string x, .string y => some (decide (x < y))
  | .bigint i, .string s => (StringNumeric.toBigInt s).map fun j => decide (i < j)
  | .string s, .bigint i => (StringNumeric.toBigInt s).map fun j => decide (j < i)
  | x, y => numericLess (numeric x) (numeric y)

open JS.Number in
private def numericEqual : Int ⊕ JS.Number → Int ⊕ JS.Number → Bool
  | .inr a, .inr b => a.strictEq b
  | .inl a, .inl b => decide (a = b)
  | .inr (.finite sign m), .inl i | .inl i, .inr (.finite sign m) =>
    decide (signed sign (units m.val) = i * (scale : Int))
  | _, _ => false

def loose (x y : Value) : Bool :=
  if nullish x || nullish y then nullish x && nullish y
  else
    match x, y with
    | .string s, .string t => decide (s = t)
    | .string s, .bigint i | .bigint i, .string s => StringNumeric.toBigInt s == some i
    | _, _ => numericEqual (numeric x) (numeric y)

/-- Both operands completed. The unordered result of a comparison is
different from false, which matters for <= and >=. -/
def Op.apply (op : Op) (x y : Value) : Except Fault Value :=
  match op with
  | .mul => Arithmetic.applyOp .mul x y
  | .div => Arithmetic.applyOp .div x y
  | .rem => Arithmetic.applyOp .rem x y
  | .add => Arithmetic.applyOp .add x y
  | .sub => Arithmetic.applyOp .sub x y
  | .lt => .ok (.bool (less x y == some true))
  | .gt => .ok (.bool (less y x == some true))
  | .le => .ok (.bool (less y x == some false))
  | .ge => .ok (.bool (less x y == some false))
  | .strictEq => .ok (.bool (Equality.Op.strictEq.result x y))
  | .strictNe => .ok (.bool (Equality.Op.strictNe.result x y))
  | .eq => .ok (.bool (loose x y))
  | .ne => .ok (.bool (!loose x y))
  | .andThen | .orElse | .coalesce => .ok y

def Tree.eval (args : List Value) : Term → Except Fault Value
  | .first => .ok (args[0]?.getD .undefined)
  | .second => .ok (args[1]?.getD .undefined)
  | .undefined => .ok .undefined
  | .null => .ok .null
  | .nan => .ok (.number .nan)
  | .infinity => .ok (.number .posInf)
  | .bool b => .ok (.bool b)
  | .number bits => .ok (.number (.ofBits bits))
  | .bigint n => .ok (.bigint n)
  | .negated t => do return .bool (!truth (← t.eval args))
  | .binary op l r => do
    let v ← l.eval args
    if op.keep v then return v
    op.apply v (← r.eval args)
  | .choose test yes no => do
    if truth (← test.eval args) then yes.eval args else no.eval args

/-- No derivation is required or supplied for an unselected expression.
When the right operand runs, a failure there precedes the operation. -/
inductive Evaluates (args : List Value) : SourceTerm → Except Fault Value → Prop where
  | first : Evaluates args .first (.ok (args[0]?.getD .undefined))
  | second : Evaluates args .second (.ok (args[1]?.getD .undefined))
  | undefined : Evaluates args .undefined (.ok .undefined)
  | null : Evaluates args .null (.ok .null)
  | nan : Evaluates args .nan (.ok (.number .nan))
  | infinity : Evaluates args .infinity (.ok (.number .posInf))
  | bool (b) : Evaluates args (.bool b) (.ok (.bool b))
  | number (n) : Evaluates args (.number n) (.ok (.number (.ofNat n)))
  | bigint (n) : Evaluates args (.bigint n) (.ok (.bigint n))
  | negFailed {t f} (arg : Evaluates args t (.error f)) : Evaluates args (.negated t) (.error f)
  | neg {t x} (arg : Evaluates args t (.ok x)) : Evaluates args (.negated t) (.ok (.bool (!truth x)))
  | leftFailed {op l r f} (left : Evaluates args l (.error f)) :
      Evaluates args (.binary op l r) (.error f)
  | skip {op : Op} {l r x} (left : Evaluates args l (.ok x)) (keep : op.keep x) :
      Evaluates args (.binary op l r) (.ok x)
  | rightFailed {op : Op} {l r x f} (left : Evaluates args l (.ok x)) (next : op.keep x = false)
      (right : Evaluates args r (.error f)) : Evaluates args (.binary op l r) (.error f)
  | binary {op : Op} {l r x y} (left : Evaluates args l (.ok x)) (next : op.keep x = false)
      (right : Evaluates args r (.ok y)) : Evaluates args (.binary op l r) (op.apply x y)
  | testFailed {g y n f} (test : Evaluates args g (.error f)) :
      Evaluates args (.choose g y n) (.error f)
  | yes {g y n x r} (test : Evaluates args g (.ok x)) (pos : truth x)
      (branch : Evaluates args y r) : Evaluates args (.choose g y n) r
  | no {g y n x r} (test : Evaluates args g (.ok x)) (neg : truth x = false)
      (branch : Evaluates args n r) : Evaluates args (.choose g y n) r

theorem Tree.evaluates (args : List Value) (raw : SourceTerm) :
    Evaluates args raw (raw.encode.eval args) := by
  induction raw with
  | first => exact .first
  | second => exact .second
  | undefined => exact .undefined
  | null => exact .null
  | bool b => exact .bool b
  | nan => exact .nan
  | infinity => exact .infinity
  | bigint n => exact .bigint n
  | number n =>
    rw [Tree.encode, Tree.eval, JS.Number.ofBits_toBits]
    exact .number n
  | negated t ih =>
    rw [Tree.encode, Tree.eval]
    cases h : t.encode.eval args <;> rw [h] at ih
    · exact .negFailed ih
    · exact .neg ih
  | binary op l r il ir =>
    rw [Tree.encode, Tree.eval]
    cases hl : l.encode.eval args <;> rw [hl] at il
    · exact .leftFailed il
    · rename_i x
      simp only [bind, Except.bind]
      cases hk : op.keep x with
      | true => exact .skip il hk
      | false =>
        cases hr : r.encode.eval args <;> rw [hr] at ir
        · exact .rightFailed il hk ir
        · exact .binary il hk ir
  | choose g y n ig iy ino =>
    rw [Tree.encode, Tree.eval]
    cases h : g.encode.eval args <;> rw [h] at ig
    · exact .testFailed ig
    · rename_i x
      simp only [bind, Except.bind]
      cases test : truth x with
      | true => exact .yes ig test iy
      | false => exact .no ig test ino

theorem Evaluates.result {args raw r} (h : Evaluates args raw r) :
    raw.encode.eval args = r := by
  induction h with
  | first | second | undefined | null | nan | infinity | bool | bigint => rfl
  | number => simp [Tree.encode, Tree.eval]
  | negFailed _ ih | neg _ ih | leftFailed _ ih | testFailed _ ih =>
    rw [Tree.encode, Tree.eval, ih]
    rfl
  | skip _ keep ih => simp [Tree.encode, Tree.eval, ih, keep, bind, Except.bind]; rfl
  | binary _ next _ il ir | rightFailed _ next _ il ir =>
    simp [Tree.encode, Tree.eval, il, next, ir, bind, Except.bind]
    rfl
  | yes _ test _ ig ib | no _ test _ ig ib =>
    simp [Tree.encode, Tree.eval, ig, test, ib, bind, Except.bind]

private def value : Int ⊕ JS.Number → Value
  | .inl i => .bigint i
  | .inr n => .number n

private theorem numeric_agrees (a b : Int ⊕ JS.Number) :
    binary .lt (value a) (value b) = .ok (.bool (numericLess a b == some true)) ∧
    binary .ge (value a) (value b) = .ok (.bool (numericLess a b == some false)) ∧
    (value a).looseEq (value b) = numericEqual a b := by
  rcases a with i | (_ | _ | _) <;> rcases b with j | (_ | _ | _) <;> exact ⟨rfl, rfl, rfl⟩

private theorem lt_agrees (x y : Value) :
    binary .lt x y = .ok (.bool (less x y == some true)) := by
  have h := (numeric_agrees (numeric x) (numeric y)).1
  cases x <;> cases y <;> first | rfl | exact h

private theorem ge_agrees (x y : Value) :
    binary .ge x y = .ok (.bool (less x y == some false)) := by
  have h := (numeric_agrees (numeric x) (numeric y)).2.1
  cases x <;> cases y <;> first | rfl | exact h

private theorem loose_agrees (x y : Value) : x.looseEq y = loose x y := by
  have h := (numeric_agrees (numeric x) (numeric y)).2.2
  cases x <;> cases y <;> first | rfl | exact h

/-- Keep both inequality spellings distinct in the source even though
their target forms use logical negation of an equality test. -/
def Op.expr (op : Op) (l r : Expr) : Expr :=
  match op with
  | .mul => .bin .mul l r
  | .div => .bin .div l r
  | .rem => .bin .rem l r
  | .add => .bin .add l r
  | .sub => .bin .sub l r
  | .lt => .bin .lt l r
  | .le => .bin .le l r
  | .gt => .bin .gt l r
  | .ge => .bin .ge l r
  | .eq => .bin .eq l r
  | .ne => .negated (.bin .eq l r)
  | .strictEq => .bin .strictEq l r
  | .strictNe => .negated (.bin .strictEq l r)
  | .andThen => .andThen l r
  | .orElse => .orElse l r
  | .coalesce => .coalesce l r

theorem Op.eval (op : Op) (env : Env) (l r : Expr) :
    (op.expr l r).eval env = (do
      let x ← l.eval env
      if op.keep x then return x
      op.apply x (← r.eval env)) := by
  cases op <;> simp only [Op.expr, Expr.eval, Op.keep, truth_eq, nullish_eq]
  all_goals
    cases l.eval env <;> cases r.eval env <;>
      simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, if_false, Op.apply]
  case mul.ok.ok => exact Arithmetic.operator_agrees .mul _ _
  case div.ok.ok => exact Arithmetic.operator_agrees .div _ _
  case rem.ok.ok => exact Arithmetic.operator_agrees .rem _ _
  case add.ok.ok => exact Arithmetic.operator_agrees .add _ _
  case sub.ok.ok => exact Arithmetic.operator_agrees .sub _ _
  case lt.ok.ok => exact lt_agrees _ _
  case le.ok.ok x y => exact ge_agrees y x
  case gt.ok.ok x y => exact lt_agrees y x
  case ge.ok.ok => exact ge_agrees _ _
  case eq.ok.ok => rw [← loose_agrees]; rfl
  case ne.ok.ok => rw [← loose_agrees]; rfl
  case strictEq.ok.ok => rw [Equality.strict_result]; rfl
  case strictNe.ok.ok => rw [Equality.different_result]; rfl
  all_goals
    rename_i x y
    first | cases x.truthy <;> rfl | cases x.nullish <;> rfl

def Tree.expr (x : String) (y : Option String) : Term → Expr
  | .first => .read x
  | .second => match y with
    | some z => .read z
    | none => .lit .undefined
  | .undefined => .lit .undefined
  | .null => .lit .null
  | .nan => .lit (.number .nan)
  | .infinity => .lit (.number .posInf)
  | .bool b => .lit (.bool b)
  | .number bits => .lit (.number (.ofBits bits))
  | .bigint n => .lit (.bigint n)
  | .negated t => .negated (t.expr x y)
  | .binary op l r => op.expr (l.expr x y) (r.expr x y)
  | .choose g t e => .choose (g.expr x y) (t.expr x y) (e.expr x y)

def returning (x : String) (y : Option String) (e : Expr) (args : List Value) : Stmt :=
  let body := Stmt.ret e
  .seq (.declare x true (.lit (args[0]?.getD .undefined))) (match y with
    | none => body
    | some z => .seq (.declare z true (.lit (args[1]?.getD .undefined))) body)

def target (x : String) (y : Option String) (t : Term) := returning x y (t.expr x y)

def frame (x : String) (y : Option String) (args : List Value) : Env :=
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
  | undefined | null | nan | infinity | bool | number | bigint => rfl
  | negated t ih =>
    simp only [Tree.expr, Tree.eval, Expr.eval, ih bound, truth_eq]
  | binary op l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp bound
    rw [Tree.expr, Op.eval, Tree.eval, il hl, ir hr]
  | choose g t e ig it ie =>
    obtain ⟨both, he⟩ := Bool.and_eq_true_iff.mp bound
    obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp both
    simp only [Tree.expr, Tree.eval, Expr.eval, ig hg, it ht, ie he, truth_eq]

abbrev Event := Arithmetic.Event
abbrev event := Arithmetic.event
abbrev outcome := Arithmetic.outcome

private theorem declared {env next : Env} {x : String} {v : Value} (k : Kont)
    (h : env.init x v = .ok next) : machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], .unwind next .normal k) := by
  have edge : machine.step (.exec env (.declare x true (.lit v)) k) =
      some ([], match env.init x v with
        | .ok new => .unwind new .normal k
        | .error f => .unwind env (.thrown f) k) := rfl
  rw [edge, h]

private theorem returned (env : Env) (e : Expr) :
    machine.run 3 (.exec env (.ret e) (.scope .halt)) = ([event (e.eval env)], .done) := by
  have edge : machine.step (.exec env (.ret e) (.scope .halt)) =
      some ([], match e.eval env with
        | .ok v => .unwind env (.returned v) (.scope .halt)
        | .error f => .unwind env (.thrown f) (.scope .halt)) := rfl
  rw [Machine.run, edge]
  cases e.eval env <;> rfl

/-- The call frame for a single returned expression, independent of its
syntax. Missing arguments initialize writable parameters to undefined. -/
theorem returning_run {x : String} {y : Option String} (distinct : some x ≠ y)
    (e : Expr) (args : List Value) :
    (start (returning x y e args)).map (machine.run (if y.isSome then 9 else 6)) =
      some ([event (e.eval (frame x y args))], .done) := by
  let l := args[0]?.getD .undefined
  let r := args[1]?.getD .undefined
  cases y with
  | none =>
    let initial : Env := Env.bind x true none (.scope .empty)
    have first : initial.init x l = .ok (frame x none args) := by
      simp [initial, frame, Env.init, Env.update, l]
    have valid : (returning x none e args).valid false = true := rfl
    rw [start, if_pos valid]
    change some (machine.run 5 (.exec initial (.declare x true (.lit l))
      (.next (.ret e) (.scope .halt)))) = _
    rw [Machine.run, declared _ first]
    exact congrArg some (returned _ _)
  | some z =>
    have ne : x ≠ z := fun eq => distinct (congrArg some eq)
    have valid : (returning x (some z) e args).valid false = true := by
      change (decide ([x, z].Nodup) && true && true) = true
      simp [ne]
    let initial : Env := Env.bind x true none (.bind z true none (.scope .empty))
    let half : Env := Env.bind x true (some l) (.bind z true none (.scope .empty))
    have first : initial.init x l = .ok half := by simp [initial, half, Env.init, Env.update]
    have second : half.init z r = .ok (frame x (some z) args) := by
      simp [half, frame, Env.init, Env.update, Except.map, ne, l, r]
    rw [start, if_pos valid]
    let rest := Stmt.seq (.declare z true (.lit r)) (.ret e)
    change some (machine.run 8 (.exec initial (.declare x true (.lit l))
      (.next rest (.scope .halt)))) = _
    rw [Machine.run, declared _ first]
    change some (machine.run 5 (.exec half (.declare z true (.lit r))
      (.next (.ret e) (.scope .halt)))) = _
    rw [Machine.run, declared _ second]
    exact congrArg some (returned _ _)

theorem local_trace {x : String} {y : Option String} {t : Term}
    (distinct : some x ≠ y) (bound : t.bound y) (args : List Value) (ys : List Local.Event) :
    Local.Observes (target x y t args) ys ↔ ys = [event (t.eval args)] := by
  have run := returning_run distinct (t.expr x y) args
  rw [expr_eval distinct bound] at run
  have obs : Local.Observes (target x y t args) [event (t.eval args)] :=
    (observes_iff ..).mpr ⟨_, run⟩
  exact ⟨fun he => he.unique obs, fun he => he.symm ▸ obs⟩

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

def Correct (bytes : List UInt8) (entry x : String) (y : Option String) (t : Term)
    (f : List Value → Stmt) : Prop :=
  (parse bytes = some (entry, x, y, t) ∧ f = target x y t) ∧ ∀ args : List Value,
    (∀ xs, ByteTrace bytes entry args xs ↔
      xs = [.initialized, .resolved entry, outcome (t.eval args)]) ∧
    (∀ ys, Local.Observes (f args) ys ↔ ys = [event (t.eval args)])

theorem certify {bytes entry x y t f} (parsed : parse bytes = some (entry, x, y, t))
    (generated : f = target x y t) : Correct bytes entry x y t f := by
  subst f
  obtain ⟨raw, h, rfl⟩ := parse_sound parsed
  have source := byte_trace h
  obtain ⟨_, _, _, distinct, _, _, _, bound⟩ := h
  have well : raw.encode.bound y := by rw [Tree.bound_encode]; exact bound
  exact ⟨⟨parsed, rfl⟩, fun args => ⟨source args, local_trace distinct well args⟩⟩

namespace Correct

variable {bytes : List UInt8} {entry x : String} {y : Option String} {t : Term} {f : List Value → Stmt}

theorem grammar (h : Correct bytes entry x y t f) :
    ∃ raw, Parses bytes entry x y raw ∧ raw.encode = t :=
  parse_sound h.1.1

theorem call (h : Correct bytes entry x y t f) (args : List Value) (r : Except Fault Value) :
    ByteTrace bytes entry args [.initialized, .resolved entry, outcome r] ↔
      Local.Observes (f args) [event r] := by
  rw [(h.2 args).1, (h.2 args).2]
  cases r <;> cases t.eval args <;> simp [outcome, event, Arithmetic.outcome, Arithmetic.event]

/-- Skip an arbitrary right operand, even if it would have thrown. -/
theorem skip {op : Op} {l r : Term} (h : Correct bytes entry x y (.binary op l r) f)
    {args : List Value} {v : Value} (left : l.eval args = .ok v) (keep : op.keep v)
    (ys : List Local.Event) :
    Local.Observes (f args) ys ↔ ys = [.returned v] := by
  rw [(h.2 args).2, Tree.eval, left]
  simp [bind, Except.bind, keep, pure, Except.pure, event, Arithmetic.event]

/-- Ternary evaluation needs just the test and the selected arm. -/
theorem selected {g yes no : Term} (h : Correct bytes entry x y (.choose g yes no) f)
    {args : List Value} {v : Value} (test : g.eval args = .ok v) (ys : List Local.Event) :
    Local.Observes (f args) ys ↔ ys = [event ((if v.truthy then yes else no).eval args)] := by
  rw [(h.2 args).2, Tree.eval, test]
  simp only [bind, Except.bind, truth_eq]
  cases v.truthy <;> rfl

variable {z : String}

theorem coalesce (h : Correct bytes entry x (some z) (.binary .coalesce .first .second) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔ ys = [.returned (if a.nullish then b else a)] := by
  rw [(h.2 [a, b]).2]
  simp only [Tree.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    bind, Except.bind, Op.keep, nullish_eq]
  cases a.nullish <;> rfl

theorem andThen (h : Correct bytes entry x (some z) (.binary .andThen .first .second) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔ ys = [.returned (if a.truthy then b else a)] := by
  rw [(h.2 [a, b]).2]
  simp only [Tree.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    bind, Except.bind, Op.keep, truth_eq]
  cases a.truthy <;> rfl

theorem orElse (h : Correct bytes entry x (some z) (.binary .orElse .first .second) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔ ys = [.returned (if a.truthy then a else b)] := by
  rw [(h.2 [a, b]).2]
  simp only [Tree.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    bind, Except.bind, Op.keep, truth_eq]
  cases a.truthy <;> rfl

theorem fallback (h : Correct bytes entry x (some z)
    (.choose (.binary .strictEq .first .undefined) .second .first) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔ ys = [.returned (if a = .undefined then b else a)] := by
  rw [(h.2 [a, b]).2]
  simp only [Tree.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    bind, Except.bind, Op.keep, Bool.false_eq_true, if_false, pure, Except.pure, Op.apply,
    Equality.strict_result, truth_eq]
  cases a <;> rfl

theorem guarded_div (h : Correct bytes entry x (some z)
    (.binary .andThen .first (.binary .div .second .first)) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔
      ys = [event (if a.truthy then Arithmetic.applyOp .div b a else .ok a)] := by
  rw [(h.2 [a, b]).2]
  simp only [Tree.eval, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    bind, Except.bind, Op.keep, Bool.false_eq_true, if_false, pure, Except.pure, Op.apply, truth_eq]
  cases a.truthy <;> cases Arithmetic.applyOp .div b a <;> rfl

/-- A zero BigInt returns itself without dividing. For a positive or
negative nonzero input, the quotient truncates toward zero. -/
theorem guarded_bigints (h : Correct bytes entry x (some z)
    (.binary .andThen .first (.binary .div .second .first)) f)
    (a b : Int) (ys : List Local.Event) :
    Local.Observes (f [.bigint a, .bigint b]) ys ↔
      ys = [.returned (.bigint (if a = 0 then 0 else b.tdiv a))] := by
  rw [h.guarded_div]
  by_cases hz : a = 0
  · subst a
    rfl
  · have val : Arithmetic.applyOp .div (.bigint b) (.bigint a) = .ok (.bigint (b.tdiv a)) := by
      change (match BigInt.applyOp .div b a with
        | .ok z => Except.ok (ε := Fault) (Value.bigint z)
        | .error () => .error .rangeError) = _
      simp [BigInt.applyOp, hz]
    simp [val, Value.truthy, hz, event, Arithmetic.event]

/-- With only primitives, the loose null comparison and nullish
coalescing pick the same operand for every pair of values. -/
theorem null_default (h : Correct bytes entry x (some z)
    (.choose (.binary .eq .first .null) .second .first) f)
    (a b : Value) (ys : List Local.Event) :
    Local.Observes (f [a, b]) ys ↔ ys = [.returned (if a.nullish then b else a)] := by
  rw [(h.2 [a, b]).2]
  cases a <;> rfl

end Correct

set_option maxRecDepth 4096 in
example (a b : Int) (ys : List Local.Event) :
    Local.Observes (target "x" (some "y") (.binary .andThen .first (.binary .div .second .first))
      [.bigint a, .bigint b]) ys ↔ ys = [.returned (.bigint (if a = 0 then 0 else b.tdiv a))] := by
  have h : Correct "export function div(x,y){return x && y/x;}".toUTF8.data.toList
      "div" "x" (some "y") (.binary .andThen .first (.binary .div .second .first))
      (target "x" (some "y") (.binary .andThen .first (.binary .div .second .first))) :=
    certify (by decide +kernel) rfl
  exact h.guarded_bigints a b ys

set_option maxRecDepth 4096 in
example : parse "export function f(x,y){return x ?? (y || x) ? !x : y ? true : null;}".toUTF8.data.toList =
    some ("f", "x", some "y", .choose (.binary .coalesce .first (.binary .orElse .second .first))
      (.negated .first) (.choose .second (.bool true) .null)) := by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function f(x,y){return x ?? y || x;}".toUTF8.data.toList = none :=
  by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function undefined(x){return x ?? undefined;}".toUTF8.data.toList = none :=
  by decide +kernel

set_option maxRecDepth 4096 in
example : parse "export function f(x,undefined){return x ?? undefined;}".toUTF8.data.toList =
    some ("f", "x", some "undefined", .binary .coalesce .first .second) := by decide +kernel

end Lemma.Source.Local.Conditional
