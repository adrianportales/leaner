import Leaner.Source.Heap.Certified.Source

/-!
An independent source language for a named strict ECMAScript module.
This reader takes the entire byte list. It needs neither an external
syntax tree nor the heap interpreter. ASCII source offsets coincide with
the UTF-16 offsets used for Function.prototype.toString.

One function has simple parameters, zero or more initialized const/let
bindings and a final return or throw. All references must resolve to a
parameter or earlier local. There is no mutation, so earlier declarations
can be evaluated in order without observing later uninitialized cells.
Arguments and integer literals are mathematical BigInts. Unary plus
performs ToNumber and fails on BigInt (ECMA-262 2025 §13.5.4).
-/
namespace Leaner.Source.Heap.Certified.Expressions

inductive Expr where
  | literal (n : Nat)
  | ref (name : String)
  | minus (e : Expr)
  | plus (e : Expr)
  | binary (op : Op) (left right : Expr)
  deriving DecidableEq, Repr

structure Local where
  name : String
  writable : Bool
  value : Expr
  deriving DecidableEq, Repr

structure Formula where
  name : String
  params : List String
  locals : List Local
  exit : Exit
  value : Expr
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- Token vocabulary shared by the straight-line and branching grammars.
Long operators are maximal tokens, never assembled across trivia. -/
inductive Kind where
  | word (s : String)
  | number (n : Nat)
  | punct (c : Char)
  | op (symbol : String)

structure Token where
  kind : Kind
  offset : Nat
  newline : Bool

private def line (c : Char) : Bool := c == '\r' || c == '\n'

private def space (c : Char) : Bool :=
  line c || c == ' ' || c == '\t' || c == '\x0b' || c == '\x0c'

private def first (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'

private def part (c : Char) : Bool := first c || c.isDigit

/-- All words passed to this check are maximal IdentifierName tokens.
The strict module restrictions apply also to the exported function. -/
def permitted (name : String) : Bool :=
  !["arguments", "await", "break", "case", "catch", "class", "const", "continue",
    "debugger", "default", "delete", "do", "else", "enum", "eval", "export", "extends",
    "false", "finally", "for", "function", "if", "implements", "import", "in",
    "instanceof", "interface", "let", "new", "null", "package", "private", "protected",
    "public", "return", "static", "super", "switch", "this", "throw", "true", "try",
    "typeof", "var", "void", "while", "with", "yield"].contains name

private def comment : List Char → Option (Nat × Bool × List Char)
  | [] => none
  | '*' :: '/' :: rest => some (2, false, rest)
  | c :: rest => do
    let (n, newline, tail) ← comment rest
    return (n + 1, newline || line c, tail)

/-- A separator requires a preceding digit and consumes the permission
to end the token until another digit is read (§12.9.3). -/
private def digits (base : Nat) : List Char → Nat → Bool → Option Nat
  | ['n'], value, true => some value
  | '_' :: rest, value, true => digits base rest value false
  | c :: rest, value, _ => do
    let digit ←
      if c.isDigit then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (10 + c.toNat - 'a'.toNat)
      else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
      else none
    guard (digit < base)
    digits base rest (base * value + digit) true
  | [], _, _ => none

private def numeral : List Char → Option Nat
  | ['0', 'n'] => some 0
  | '0' :: 'x' :: rest | '0' :: 'X' :: rest => digits 16 rest 0 false
  | '0' :: 'o' :: rest | '0' :: 'O' :: rest => digits 8 rest 0 false
  | '0' :: 'b' :: rest | '0' :: 'B' :: rest => digits 2 rest 0 false
  | '0' :: _ => none
  | cs => digits 10 cs 0 false

/-- Preserve line terminators, including those inside block comments,
for the restricted return and throw productions. Consume the longest
word or literal and reject the distinct update operators ++ and --. -/
def lex : Nat → List Char → Nat → Bool → Option (List Token)
  | _, [], _, _ => some []
  | 0, _ :: _, _, _ => none
  | fuel + 1, '/' :: '/' :: rest, pos, newline =>
    let (ignored, tail) := rest.span (!line ·)
    lex fuel tail (pos + ignored.length + 2) newline
  | fuel + 1, '/' :: '*' :: rest, pos, newline => do
    let (n, seen, tail) ← comment rest
    lex fuel tail (pos + n + 2) (newline || seen)
  | fuel + 1, c :: rest, pos, newline => do
    if space c then
      let (ignored, tail) := rest.span space
      return ← lex fuel tail (pos + ignored.length + 1) (newline || line c || ignored.any line)
    let (kind, width, tail) ← (do
      if first c then
        let (word, tail) := rest.span part
        return (Kind.word (String.mk (c :: word)), word.length + 1, tail)
      if c.isDigit then
        let (word, tail) := rest.span part
        let value ← numeral (c :: word)
        return (Kind.number value, word.length + 1, tail)
      match c, rest with
      | '=', '=' :: '=' :: tail => return (.op "===", 3, tail)
      | '!', '=' :: '=' :: tail => return (.op "!==", 3, tail)
      | '=', '=' :: tail => return (.op "==", 2, tail)
      | '!', '=' :: tail => return (.op "!=", 2, tail)
      | '<', '=' :: tail => return (.op "<=", 2, tail)
      | '>', '=' :: tail => return (.op ">=", 2, tail)
      | '&', '&' :: tail => return (.op "&&", 2, tail)
      | '|', '|' :: tail => return (.op "||", 2, tail)
      | _, _ => pure ()
      guard (['(', ')', '{', '}', ',', ';', '=', '+', '-', '*', '!', '<', '>', '?', ':'].contains c)
      guard ((c != '+' && c != '-') || rest.head? != some c)
      return (Kind.punct c, 1, rest))
    return ⟨kind, pos, newline⟩ :: (← lex fuel tail (pos + width) false)

private def operator : Kind → Option (Op × Nat)
  | .punct '+' => some (.add, 1)
  | .punct '-' => some (.sub, 1)
  | .punct '*' => some (.mul, 2)
  | _ => none

/- The threshold for the right operand is strictly greater than the
precedence of the operator, so equal-precedence chains associate left.
Parentheses reset the threshold. Unary signs bind above multiplication. -/
mutual
private def expression (names : List String) :
    Nat → Nat → List Token → Option (Expr × List Token)
  | 0, _, _ | _, _, [] => none
  | fuel + 1, threshold, tok :: rest => do
    let (left, tail) ← (match tok.kind with
      | .word name => do
        guard (names.contains name)
        return (Expr.ref name, rest)
      | .number n => some (Expr.literal n, rest)
      | .punct '(' => do
        let (e, ⟨.punct ')', _, _⟩ :: tail) ← expression names fuel 0 rest | none
        return (e, tail)
      | .punct '-' => do
        let (e, tail) ← expression names fuel 3 rest
        return (Expr.minus e, tail)
      | .punct '+' => do
        let (e, tail) ← expression names fuel 3 rest
        return (Expr.plus e, tail)
      | _ => none)
    more names fuel threshold left tail

private def more (names : List String) :
    Nat → Nat → Expr → List Token → Option (Expr × List Token)
  | 0, _, _, _ => none
  | fuel + 1, threshold, left, ts => do
    let tok :: tail := ts | return (left, ts)
    let some (op, rank) := operator tok.kind | return (left, ts)
    if rank < threshold then return (left, ts)
    let (right, rest) ← expression names fuel (rank + 1) tail
    more names fuel threshold (.binary op left right) rest
end

private def readExpr (names : List String) (ts : List Token) : Option (Expr × List Token) :=
  expression names (ts.length * 2 + 2) 0 ts

def params : Nat → List String → List Token → Option (List String × List Token)
  | _, acc, ⟨.punct ')', _, _⟩ :: rest => some (acc.reverse, rest)
  | fuel + 1, acc, ⟨.word name, _, _⟩ :: rest => do
    guard (permitted name && !acc.contains name)
    match rest with
    | ⟨.punct ',', _, _⟩ :: tail => params fuel (name :: acc) tail
    | ⟨.punct ')', _, _⟩ :: tail => return ((name :: acc).reverse, tail)
    | _ => none
  | _, _, _ => none

private def finish (names : List String) (how : Exit) (ts : List Token) :
    Option (Exit × Expr × Nat) := do
  let tok :: _ := ts | none
  guard (!tok.newline)
  let (value, tail) ← readExpr names ts
  let rest := match tail with
    | ⟨.punct ';', _, _⟩ :: rest => rest
    | _ => tail
  let ⟨.punct '}', pos, _⟩ :: trailing := rest | none
  -- A trailing semicolon after the function is an empty module item.
  guard (trailing.all fun t => match t.kind with | .punct ';' => true | _ => false)
  return (how, value, pos + 1)

/-- A comma continues a declaration list of the same kind. Without a
semicolon, a following declaration, return or throw needs a line break. -/
private def body : Nat → List String → List Local → Option Bool → List Token →
    Option (List Local × Exit × Expr × Nat)
  | 0, _, _, _, _ => none
  | fuel + 1, names, acc, pending, ts => do
    if pending.isNone then
      match ts with
      | ⟨.word "return", _, _⟩ :: rest => return (acc.reverse, ← finish names .normal rest)
      | ⟨.word "throw", _, _⟩ :: rest => return (acc.reverse, ← finish names .abrupt rest)
      | _ => pure ()
    let (writable, rest) ← match pending, ts with
      | some w, _ => some (w, ts)
      | none, ⟨.word "const", _, _⟩ :: rest => some (false, rest)
      | none, ⟨.word "let", _, _⟩ :: rest => some (true, rest)
      | _, _ => none
    let ⟨.word name, _, _⟩ :: ⟨.punct '=', _, _⟩ :: rest := rest | none
    guard (permitted name && !names.contains name)
    let (value, tail) ← readExpr names rest
    let decls := Local.mk name writable value :: acc
    match tail with
    | ⟨.punct ',', _, _⟩ :: tail => body fuel (name :: names) decls (some writable) tail
    | ⟨.punct ';', _, _⟩ :: tail => body fuel (name :: names) decls none tail
    | ⟨_, _, true⟩ :: _ => body fuel (name :: names) decls none tail
    | _ => none

def text (bytes : List UInt8) : String := String.mk (bytes.map fun b => Char.ofNat b.toNat)

def parse (bytes : List UInt8) : Option Formula := do
  guard (bytes.all fun b => b < 128)
  let ⟨.word "export", _, _⟩ :: ⟨.word "function", start, _⟩ :: ⟨.word name, _, _⟩ ::
      ⟨.punct '(', _, _⟩ :: rest ← lex bytes.length (text bytes).toList 0 false | none
  guard (permitted name)
  let (args, ⟨.punct '{', _, _⟩ :: rest) ← params rest.length [] rest | none
  let (locals, how, value, stop) ← body rest.length args [] none rest
  return ⟨name, args, locals, how, value, start, stop - start⟩

abbrev Env := List (String × Int)

inductive Failure where
  | typeError
  | referenceError
  deriving DecidableEq, Repr

inductive Completion where
  | big (how : Exit) (value : Int)
  | failed (why : Failure)
  deriving DecidableEq, Repr

/-- The source rules stop at the first abrupt completion. In particular
a failed left operand does not require a right-operand derivation. -/
inductive Evaluates (scope : Env) : Expr → Except Failure Int → Prop where
  | literal (n : Nat) : Evaluates scope (.literal n) (.ok n)
  | ref {name v} (found : scope.lookup name = some v) : Evaluates scope (.ref name) (.ok v)
  | missing {name} (absent : scope.lookup name = none) :
      Evaluates scope (.ref name) (.error .referenceError)
  | minus {a x} (arg : Evaluates scope a (.ok x)) : Evaluates scope (.minus a) (.ok (-x))
  | minusFailed {a f} (arg : Evaluates scope a (.error f)) :
      Evaluates scope (.minus a) (.error f)
  | plus {a x} (arg : Evaluates scope a (.ok x)) : Evaluates scope (.plus a) (.error .typeError)
  | plusFailed {a f} (arg : Evaluates scope a (.error f)) :
      Evaluates scope (.plus a) (.error f)
  | binary {a b x y} (op : Op) (left : Evaluates scope a (.ok x))
      (right : Evaluates scope b (.ok y)) :
      Evaluates scope (.binary op a b) (.ok (op.eval x y))
  | leftFailed {a b f op} (left : Evaluates scope a (.error f)) :
      Evaluates scope (.binary op a b) (.error f)
  | rightFailed {a b x f op} (left : Evaluates scope a (.ok x))
      (right : Evaluates scope b (.error f)) : Evaluates scope (.binary op a b) (.error f)

def eval (scope : Env) : Expr → Except Failure Int
  | .literal n => .ok n
  | .ref name => match scope.lookup name with
    | some x => .ok x
    | none => .error .referenceError
  | .minus e => do return -(← eval scope e)
  | .plus e => do
    discard <| eval scope e
    throw .typeError
  | .binary op a b => do return op.eval (← eval scope a) (← eval scope b)

theorem Evaluates.unique {scope : Env} {e : Expr} {result : Except Failure Int}
    (h : Evaluates scope e result) : eval scope e = result := by
  induction h <;> simp only [eval, *] <;> rfl

theorem evaluates (scope : Env) (e : Expr) : Evaluates scope e (eval scope e) := by
  induction e with
  | literal => exact .literal _
  | ref name =>
    unfold eval
    cases found : scope.lookup name with
    | none => exact .missing found
    | some => exact .ref found
  | minus e ih =>
    unfold eval
    cases h : eval scope e <;> rw [h] at ih
    · exact .minusFailed ih
    · exact .minus ih
  | plus e ih =>
    unfold eval
    cases h : eval scope e <;> rw [h] at ih
    · exact .plusFailed ih
    · exact .plus ih
  | binary op a b left right =>
    unfold eval
    cases ha : eval scope a <;> rw [ha] at left
    · exact .leftFailed left
    cases hb : eval scope b <;> rw [hb] at right
    · exact .rightFailed left right
    · exact .binary op left right

inductive Executes (how : Exit) (output : Expr) : Env → List Local → Completion → Prop where
  | done {scope v} (arg : Evaluates scope output (.ok v)) :
      Executes how output scope [] (.big how v)
  | failed {scope f} (arg : Evaluates scope output (.error f)) :
      Executes how output scope [] (.failed f)
  | next {scope x rest v result} (arg : Evaluates scope x.value (.ok v))
      (tail : Executes how output ((x.name, v) :: scope) rest result) :
      Executes how output scope (x :: rest) result
  | stopped {scope x rest f} (arg : Evaluates scope x.value (.error f)) :
      Executes how output scope (x :: rest) (.failed f)

def run (how : Exit) (output : Expr) (scope : Env) : List Local → Completion
  | [] => match eval scope output with
    | .ok x => .big how x
    | .error f => .failed f
  | x :: rest => match eval scope x.value with
    | .ok v => run how output ((x.name, v) :: scope) rest
    | .error f => .failed f

theorem Executes.unique {how : Exit} {output : Expr} {scope : Env} {locals : List Local}
    {result : Completion} (h : Executes how output scope locals result) :
    run how output scope locals = result := by
  induction h with
  | done arg | failed arg | stopped arg => simp [run, arg.unique]
  | next arg _ ih => simp [run, arg.unique, ih]

theorem executes (how : Exit) (output : Expr) (scope : Env) (locals : List Local) :
    Executes how output scope locals (run how output scope locals) := by
  induction locals generalizing scope with
  | nil =>
    have arg := evaluates scope output
    unfold run
    cases h : eval scope output <;> rw [h] at arg
    · exact .failed arg
    · exact .done arg
  | cons x rest ih =>
    have arg := evaluates scope x.value
    unfold run
    cases h : eval scope x.value <;> rw [h] at arg
    · exact .stopped arg
    · exact .next arg (ih _)

def Formula.answer (f : Formula) (args : List Int) : Completion :=
  run f.exit f.value (f.params.zip args) f.locals

/-- An invocation of the sole named export with the declared number
of mathematical BigInt arguments. -/
def Observes (bytes : List UInt8) (name : String) (args : List Int) (result : Completion) : Prop :=
  ∃ f, parse bytes = some f ∧ f.name = name ∧ args.length = f.params.length ∧
    Executes f.exit f.value (f.params.zip args) f.locals result

theorem observes_iff {bytes : List UInt8} {f : Formula} (parsed : parse bytes = some f)
    {args : List Int} (arity : args.length = f.params.length) (result : Completion) :
    Observes bytes f.name args result ↔ result = f.answer args := by
  constructor
  · rintro ⟨g, hg, _, _, ran⟩
    obtain rfl := Option.some.inj (hg.symm.trans parsed)
    exact ran.unique.symm
  · rintro rfl
    exact ⟨f, parsed, rfl, arity, executes _ _ _ _⟩

/- Kernel checks on the independent reader, including rejected inputs. -/
example : (parse "export function f(x,y){const t=x-2n*y\nreturn -(t-0Xf_fn)}".toUTF8.data.toList).map
    (·.answer [7, 3]) = some (.big .normal 254) := by decide +kernel

example : parse "export function f(x){return/*\r*/x}".toUTF8.data.toList = none := by decide +kernel

example : parse "export function f(x){return x--1n}".toUTF8.data.toList = none := by decide +kernel

example : parse "export function f(x){let y=y;return y}".toUTF8.data.toList = none := by decide +kernel

example : parse "export function f(){return 0b1__1n}".toUTF8.data.toList = none := by decide +kernel

example : (parse "export function f(x){const y=+x;throw x}".toUTF8.data.toList).map
    (·.answer [3]) = some (.failed .typeError) := by decide +kernel

end Leaner.Source.Heap.Certified.Expressions
