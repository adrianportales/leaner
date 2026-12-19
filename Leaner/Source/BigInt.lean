import Leaner.Source.Machine

/-!
Strict, import-free functions of two primitive BigInts. The expression sorts
exclude implicit coercions: both operands of <= are BigInts and both operands
of || are Booleans. The receiver is undefined. The environment has exactly
two slots, no free names, and no writes after parameter instantiation.
The caller provides sufficient resources for mathematical integer operations.
-/
namespace Leaner.Source.BigInt

inductive Op where
  | add | sub | mul | div | rem
  deriving Repr, DecidableEq

/-- ECMA-262 2025 §6.1.6.2. For divide and remainder a zero divisor
produces a RangeError. Lean's default integer division would round down. -/
def applyOp (op : Op) (x y : Int) : Except Unit Int :=
  match op with
  | .add => .ok (x + y)
  | .sub => .ok (x - y)
  | .mul => .ok (x * y)
  | .div => if y = 0 then .error () else .ok (x.tdiv y)
  | .rem => if y = 0 then .error () else .ok (x.tmod y)

inductive Term where
  | first | second
  | lit (value : Int)
  | binary (op : Op) (left right : Term)
  deriving Repr, DecidableEq

inductive Test where
  | le (left right : Term)
  | either (left right : Test)
  deriving Repr, DecidableEq

inductive Body where
  | ret (value : Term)
  | early (guard : Test) (value : Term) (rest : Body)
  | choose (guard : Test) (yes no : Term)
  deriving Repr, DecidableEq

structure Module where
  name : String
  body : Body
  deriving Repr, DecidableEq

structure Args where
  first : Int
  second : Int
  deriving Repr, DecidableEq

/-- The continuation types make a BigInt in a Boolean slot unrepresentable. -/
inductive BoolK where
  | either (right : Test) (next : BoolK)
  | early (value : Term) (rest : Body)
  | choose (yes no : Term)
  deriving Repr, DecidableEq

inductive IntK where
  | left (op : Op) (right : Term) (next : IntK)
  | right (op : Op) (left : Int) (next : IntK)
  | leLeft (right : Term) (next : BoolK)
  | leRight (left : Int) (next : BoolK)
  | ret
  deriving Repr, DecidableEq

inductive State where
  | initialize (entry : String) (args : Args)
  | evaluate (entry : String) (args : Args)
  | resolve (entry : String) (args : Args)
  | call (args : Args)
  | body (env : Args) (code : Body)
  | term (env : Args) (expr : Term) (k : IntK)
  | int (env : Args) (value : Int) (k : IntK)
  | test (env : Args) (guard : Test) (k : BoolK)
  | bool (env : Args) (value : Bool) (k : BoolK)
  | returning (value : Int)
  | throwingRangeError
  | done
  deriving Repr, DecidableEq

inductive Event where
  | initialized
  | resolved (name : String)
  | normal (value : Int)
  | rangeError
  | visibleWrite (name : String)
  | external (name : String)
  deriving Repr, DecidableEq

/-- Evaluate operands left to right. With no catch or finally in the grammar,
an exception discards the entire pending continuation. A missing export is
outside the call protocol, never a catchable language exception. -/
def step (m : Module) : State → Option (List Event × State)
  | .initialize entry args => some ([], .evaluate entry args)
  | .evaluate entry args => some ([.initialized], .resolve entry args)
  | .resolve entry args =>
    if entry = m.name then some ([.resolved entry], .call args) else none
  | .call args => some ([], .body args m.body)
  | .body env (.ret v) => some ([], .term env v .ret)
  | .body env (.early g v rest) => some ([], .test env g (.early v rest))
  | .body env (.choose g y n) => some ([], .test env g (.choose y n))
  | .term env .first k => some ([], .int env env.first k)
  | .term env .second k => some ([], .int env env.second k)
  | .term env (.lit x) k => some ([], .int env x k)
  | .term env (.binary op l r) k => some ([], .term env l (.left op r k))
  | .int env x (.left op r k) => some ([], .term env r (.right op x k))
  | .int env y (.right op x k) =>
    match applyOp op x y with
    | .ok z => some ([], .int env z k)
    | .error () => some ([], .throwingRangeError)
  | .int env x (.leLeft r k) => some ([], .term env r (.leRight x k))
  | .int env y (.leRight x k) => some ([], .bool env (decide (x ≤ y)) k)
  | .int _ v .ret => some ([], .returning v)
  | .test env (.le l r) k => some ([], .term env l (.leLeft r k))
  | .test env (.either l r) k => some ([], .test env l (.either r k))
  | .bool env true (.either _ k) => some ([], .bool env true k)
  | .bool env false (.either r k) => some ([], .test env r k)
  | .bool env true (.early v _) => some ([], .term env v .ret)
  | .bool env false (.early _ rest) => some ([], .body env rest)
  | .bool env b (.choose y n) => some ([], .term env (if b then y else n) .ret)
  | .returning v => some ([.normal v], .done)
  | .throwingRangeError => some ([.rangeError], .done)
  | .done => none

def machine (m : Module) : Machine State Event := ⟨step m, .done, rfl⟩

/-- Observable events for a single strict call to the named export. -/
def Observes (m : Module) (args : Args) (trace : List Event) : Prop :=
  (machine m).Executes (.initialize m.name args) trace

end Leaner.Source.BigInt
