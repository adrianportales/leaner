import Leaner.Source.Heap.Certified.Expressions

/-!
Exact strict modules with finite control flow. The lexer is shared with
the straight-line grammar. No object model, VM or external AST is used
here. Parameters are mathematical BigInts. A declaration is initialized
once, before any reference to it. Every arm must reach a return or throw.

The checked operand sorts keep arithmetic and comparisons entirely in
the BigInt domain. A Boolean, a BigInt or a choice between them may be
tested, returned, thrown or stored. Logical operators preserve the value
of the selected operand. These are the operator and statement rules of
ECMA-262 (2025) §§13.5–13.14, 14.2–14.6, 14.10 and 14.14 restricted to
this grammar.
-/
namespace Leaner.Source.Heap.Certified.Branches
open Expressions (Kind Token)

inductive Comparison where
  | lt | le | gt | ge | eq | ne | strictEq | strictNe
  deriving DecidableEq, Repr

def Comparison.eval : Comparison → Int → Int → Bool
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (x > y)
  | .ge, x, y => decide (x ≥ y)
  | .eq, x, y | .strictEq, x, y => decide (x = y)
  | .ne, x, y | .strictNe, x, y => decide (x ≠ y)

inductive Binary where
  | arithmetic (op : Op)
  | compare (op : Comparison)
  | logical (and : Bool)
  deriving DecidableEq, Repr

inductive Unary where
  | plus | minus | logicalNot
  deriving DecidableEq, Repr

inductive Expr where
  | literal (n : Nat)
  | boolean (b : Bool)
  | ref (name : String)
  | unary (op : Unary) (a : Expr)
  | binary (op : Binary) (left right : Expr)
  | choose (test yes no : Expr)
  deriving DecidableEq, Repr

/-- When there is no explicit else, the false arm represents the rest of
the enclosing statement list. A block is an actual lexical environment. -/
inductive Body where
  | finish (how : Exit) (value : Expr)
  | localVar (name : String) (writable : Bool) (init : Expr) (rest : Body)
  | branch (test : Expr) (yes no : Body) (hasElse : Bool)
  | block (inner : Body)
  deriving DecidableEq, Repr

structure Formula where
  name : String
  params : List String
  body : Body
  start : Nat
  length : Nat
  deriving DecidableEq, Repr

private def operator : Kind → Option (Binary × Nat)
  | .op "||" => some (.logical false, 1)
  | .op "&&" => some (.logical true, 2)
  | .op "==" => some (.compare .eq, 3)
  | .op "!=" => some (.compare .ne, 3)
  | .op "===" => some (.compare .strictEq, 3)
  | .op "!==" => some (.compare .strictNe, 3)
  | .punct '<' => some (.compare .lt, 4)
  | .punct '>' => some (.compare .gt, 4)
  | .op "<=" => some (.compare .le, 4)
  | .op ">=" => some (.compare .ge, 4)
  | .punct '+' => some (.arithmetic .add, 5)
  | .punct '-' => some (.arithmetic .sub, 5)
  | .punct '*' => some (.arithmetic .mul, 6)
  | _ => none

/- Binary operators associate left. The two arms of ?: are full
expressions in this subset, giving right association. -/
mutual
private def expression : Nat → Nat → List Token → Option (Expr × List Token)
  | 0, _, _ | _, _, [] => none
  | fuel + 1, threshold, tok :: rest => do
    let (left, tail) ← (match tok.kind with
      | .word "true" => some (Expr.boolean true, rest)
      | .word "false" => some (Expr.boolean false, rest)
      | .word name => some (Expr.ref name, rest)
      | .number n => some (Expr.literal n, rest)
      | .punct '(' => do
        let (e, ⟨.punct ')', _, _⟩ :: tail) ← expression fuel 0 rest | none
        return (e, tail)
      | .punct c => do
        let op ← match c with
          | '+' => some Unary.plus
          | '-' => some Unary.minus
          | '!' => some Unary.logicalNot
          | _ => none
        let (e, tail) ← expression fuel 7 rest
        return (Expr.unary op e, tail)
      | _ => none)
    more fuel threshold left tail

private def more : Nat → Nat → Expr → List Token → Option (Expr × List Token)
  | 0, _, _, _ => none
  | fuel + 1, 0, left, ⟨.punct '?', _, _⟩ :: tail => do
    let (yes, ⟨.punct ':', _, _⟩ :: rest) ← expression fuel 0 tail | none
    let (no, rest) ← expression fuel 0 rest
    return (.choose left yes no, rest)
  | fuel + 1, threshold, left, ts => do
    let tok :: tail := ts | return (left, ts)
    let some (op, rank) := operator tok.kind | return (left, ts)
    if rank < threshold then return (left, ts)
    let (right, rest) ← expression fuel (rank + 1) tail
    more fuel threshold (.binary op left right) rest
end

private def readExpr (ts : List Token) : Option (Expr × List Token) :=
  expression (ts.length * 2 + 2) 0 ts

/-- ASI at a closing brace or before the next supported statement.
Restricted return and throw productions are checked separately. -/
private def terminate : List Token → Option (List Token)
  | ⟨.punct ';', _, _⟩ :: rest => some rest
  | ts@(⟨.punct '}', _, _⟩ :: _) | ts@(⟨_, _, true⟩ :: _) => some ts
  | _ => none

private def finish (how : Exit) (ts : List Token) : Option (Body × List Token) := do
  let tok :: _ := ts | none
  guard (!tok.newline)
  let (value, tail) ← readExpr ts
  return (.finish how value, ← terminate tail)

/-- A single unbraced arm may be another complete if/else. A guard
without an else requires a continuation within its statement list. This
excludes dangling unbraced arms that would borrow an outer continuation. -/
private def statements : Nat → Bool → Option Bool → List Token → Option (Body × List Token)
  | 0, _, _, _ => none
  | fuel + 1, single, pending, ts => do
    if pending.isNone then
      match ts with
      | ⟨.word "return", _, _⟩ :: tail => return ← finish .normal tail
      | ⟨.word "throw", _, _⟩ :: tail => return ← finish .abrupt tail
      | ⟨.punct '{', _, _⟩ :: tail =>
        let (inner, ⟨.punct '}', _, _⟩ :: rest) ← statements fuel false none tail | none
        return (.block inner, rest)
      | ⟨.word "if", _, _⟩ :: ⟨.punct '(', _, _⟩ :: tail =>
        let (test, ⟨.punct ')', _, _⟩ :: rest) ← readExpr tail | none
        let (yes, rest) ← statements fuel true none rest
        if let ⟨.word "else", _, _⟩ :: rest := rest then
          let (no, rest) ← statements fuel true none rest
          return (.branch test yes no true, rest)
        guard (!single)
        let (no, rest) ← statements fuel false none rest
        return (.branch test yes no false, rest)
      | _ => pure ()
    guard (!single)
    let (writable, rest) ← match pending, ts with
      | some w, _ => some (w, ts)
      | none, ⟨.word "const", _, _⟩ :: tail => some (false, tail)
      | none, ⟨.word "let", _, _⟩ :: tail => some (true, tail)
      | _, _ => none
    let ⟨.word name, _, _⟩ :: ⟨.punct '=', _, _⟩ :: rest := rest | none
    guard (Expressions.permitted name)
    let (init, tail) ← readExpr rest
    let (body, rest) ← match tail with
      | ⟨.punct ',', _, _⟩ :: rest => statements fuel false (some writable) rest
      | _ => do statements fuel false none (← terminate tail)
    return (.localVar name writable init body, rest)

private inductive Ty where
  | integer | boolean | either
  deriving DecidableEq

private def Ty.join (a b : Ty) : Ty := if a = b then a else .either

private abbrev Names := List (String × Ty)

private def sortOf (names : Names) : Expr → Option Ty
  | .literal _ => some .integer
  | .boolean _ => some .boolean
  | .ref name => names.lookup name
  | .unary .logicalNot arg => do
    discard <| sortOf names arg
    return .boolean
  | .unary _ arg => do
    guard ((← sortOf names arg) = .integer)
    return .integer
  | .binary op a b => do
    let l ← sortOf names a
    let r ← sortOf names b
    match op with
    | .logical _ => return l.join r
    | .arithmetic _ | .compare _ =>
      guard (l = .integer ∧ r = .integer)
      return match op with | .compare _ => .boolean | _ => .integer
  | .choose test yes no => do
    discard <| sortOf names test
    return (← sortOf names yes).join (← sortOf names no)

/-- Reject shadowing of an enclosing cell, including in unreachable
arms, so earlier reads cannot resolve to a later uninitialized local. -/
private def valid (names : Names) : Body → Bool
  | .finish _ value => (sortOf names value).isSome
  | .localVar name _ init rest =>
    match sortOf names init with
    | none => false
    | some ty => (names.lookup name).isNone && valid ((name, ty) :: names) rest
  | .branch test yes no _ => (sortOf names test).isSome && valid names yes && valid names no
  | .block inner => valid names inner

def parse (bytes : List UInt8) : Option Formula := do
  guard (bytes.all fun b => b < 128)
  let ⟨.word "export", _, _⟩ :: ⟨.word "function", start, _⟩ :: ⟨.word name, _, _⟩ ::
      ⟨.punct '(', _, _⟩ :: rest ←
    Expressions.lex bytes.length (Expressions.text bytes).toList 0 false | none
  guard (Expressions.permitted name)
  let (args, ⟨.punct '{', _, _⟩ :: rest) ← Expressions.params rest.length [] rest | none
  let (body, ⟨.punct '}', stop, _⟩ :: tail) ← statements rest.length false none rest | none
  guard (tail.all fun t => match t.kind with | .punct ';' => true | _ => false)
  guard (valid (args.map fun a => (a, .integer)) body)
  return ⟨name, args, body, start, stop + 1 - start⟩

inductive Scalar where
  | integer (i : Int)
  | boolean (b : Bool)
  deriving DecidableEq, Repr

def Scalar.truthy : Scalar → Bool
  | .integer i => decide (i ≠ 0)
  | .boolean b => b

/-- Outside is a failed premise of these rules, never a JavaScript
result. It can occur on malformed trees or missing parameters. -/
inductive Failure where
  | typeError
  | outside
  deriving DecidableEq, Repr

inductive Completion where
  | finish (how : Exit) (value : Scalar)
  | failed (why : Failure)
  deriving DecidableEq, Repr

abbrev Env := List (String × Scalar)
abbrev Reply := Except Failure Scalar

def Unary.apply : Unary → Scalar → Reply
  | .plus, .integer _ => .error .typeError
  | .minus, .integer x => .ok (.integer (-x))
  | .logicalNot, x => .ok (.boolean (!x.truthy))
  | _, _ => .error .outside

def Expr.eval (env : Env) : Expr → Reply
  | .literal n => .ok (.integer n)
  | .boolean b => .ok (.boolean b)
  | .ref name => match env.lookup name with
    | some x => .ok x
    | none => .error .outside
  | .unary op a => do op.apply (← a.eval env)
  | .binary (.arithmetic op) a b => do
    let .integer x ← a.eval env | throw .outside
    let .integer y ← b.eval env | throw .outside
    return .integer (op.eval x y)
  | .binary (.compare op) a b => do
    let .integer x ← a.eval env | throw .outside
    let .integer y ← b.eval env | throw .outside
    return .boolean (op.eval x y)
  | .binary (.logical and) a b => do
    let x ← a.eval env
    if x.truthy then
      if and then b.eval env else return x
    else
      if and then return x else b.eval env
  | .choose test yes no => do
    if (← test.eval env).truthy then yes.eval env else no.eval env

/-- Blocks need no restoration after their final statement. Every
statement sequence here completes abruptly (return or throw). -/
def Body.exec (env : Env) : Body → Completion
  | .finish how e => match e.eval env with
    | .ok v => .finish how v
    | .error f => .failed f
  | .localVar name _ init rest => match init.eval env with
    | .ok v => rest.exec ((name, v) :: env)
    | .error f => .failed f
  | .branch test yes no _ => match test.eval env with
    | .ok v => if v.truthy then yes.exec env else no.exec env
    | .error f => .failed f
  | .block inner => inner.exec env

def Formula.env (f : Formula) (args : List Int) : Env :=
  f.params.zip (args.map Scalar.integer)

def Formula.answer (f : Formula) (args : List Int) : Completion :=
  f.body.exec (f.env args)

def Observes (bytes : List UInt8) (name : String) (args : List Int) (result : Completion) : Prop :=
  ∃ f, parse bytes = some f ∧ f.name = name ∧ args.length = f.params.length ∧
    f.answer args = result

theorem observes_iff {bytes : List UInt8} {f : Formula} (parsed : parse bytes = some f)
    {args : List Int} (arity : args.length = f.params.length) (result : Completion) :
    Observes bytes f.name args result ↔ result = f.answer args := by
  constructor
  · rintro ⟨g, hg, _, _, equality⟩
    obtain rfl := Option.some.inj (hg.symm.trans parsed)
    exact equality.symm
  · rintro rfl
    exact ⟨f, parsed, rfl, arity, rfl⟩

private def exampleRun (text : String) (args : List Int) : Option Completion :=
  (parse text.toUTF8.data.toList).map (·.answer args)

example : exampleRun
    "export function f(x,y){if(x<y){const t=x*y;throw t}let m=y-1n\nreturn x+m}" [2, 3] =
    some (.finish .abrupt (.integer 6)) := by decide +kernel

example : exampleRun
    "export function f(x,y){if(x<y){const t=x*y;throw t}let m=y-1n\nreturn x+m}" [7, 3] =
    some (.finish .normal (.integer 9)) := by decide +kernel

example : exampleRun "export function f(x){return x ? +x : x && +x}" [0] =
    some (.finish .normal (.integer 0)) := by decide +kernel

example : exampleRun "export function f(x){return x ? +x : x && +x}" [1] =
    some (.failed .typeError) := by decide +kernel

example : exampleRun "export function f(x){return !x || x>4n && x<9n ? x===5n : false}" [5] =
    some (.finish .normal (.boolean true)) := by decide +kernel

example : parse "export function f(x){if(x) return x else throw x}".toUTF8.data.toList = none :=
  by decide +kernel

example : parse "export function f(x){if(x){return z}let z=1n;return z}".toUTF8.data.toList = none :=
  by decide +kernel

example : parse "export function f(x){return x > = 0n ? 1n : 0n}".toUTF8.data.toList = none :=
  by decide +kernel

example : parse "export function f(x){return (x<1n)+x}".toUTF8.data.toList = none :=
  by decide +kernel

end Leaner.Source.Heap.Certified.Branches
