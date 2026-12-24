import Lemma.Script.Parse
import Lemma.Source.Machine
import Lemma.Source.Value

/-!
A pure host binding and an explicit, left-to-right evaluation stack.
The only call is to the host's console.log. No file or terminal IO is
performed here. The executable consumes the resulting event trace.
-/
namespace Lemma.Script

inductive Host where
  | console
  | missing
  deriving Repr, DecidableEq

inductive Event where
  | undefined | null
  | log (value : JS.Number)
  | boolean (value : Bool)
  | string (units : List UInt16)
  deriving Repr, DecidableEq

inductive Frame where
  | right (op : Op) (expr : Expr)
  | apply (op : Op) (left : JS.Number)
  deriving Repr

inductive State where
  | ready (program : Program)
  | eval (expr : Expr) (stack : List Frame) (rest : Program)
  | value (n : JS.Number) (stack : List Frame) (rest : Program)
  | threw (fault : Source.Fault)
  deriving Repr

def applyOp : Op → JS.Number → JS.Number → JS.Number
  | .add => JS.Number.add
  | .mul => JS.Number.mul

-- Resolve console before its argument. A literal is converted to Number
-- exactly and each operation rounds independently in the binary64 model.
def step (host : Host) : State → Option (List Event × State)
  | .ready [] | .threw _ => none
  | .ready (stmt :: rest) =>
    match host with
    | .missing => some ([], .threw .referenceError)
    | .console => some ([], .eval stmt.argument [] rest)
  | .eval (.literal _ n) stack rest => some ([], .value (.ofNat n) stack rest)
  | .eval (.group _ e) stack rest => some ([], .eval e stack rest)
  | .eval (.binary _ op left right) stack rest =>
    some ([], .eval left (.right op right :: stack) rest)
  | .value n (.right op e :: stack) rest => some ([], .eval e (.apply op n :: stack) rest)
  | .value n (.apply op left :: stack) rest => some ([], .value (applyOp op left n) stack rest)
  | .value n [] rest => some ([.log n], .ready rest)

def machine (host : Host) : Source.Machine State Event :=
  ⟨step host, .ready [], rfl⟩

inductive Completion where
  | normal
  | threw (fault : Source.Fault)
  | uncaught (description : String)
  | exhausted
  deriving Repr, DecidableEq

structure Outcome where
  events : List Event
  completion : Completion
  deriving Repr, DecidableEq

def evaluate (host : Host) (fuel : Nat) (p : Program) : Outcome :=
  let (events, state) := (machine host).run fuel (.ready p)
  match state with
  | .ready [] => ⟨events, .normal⟩
  | .threw fault => ⟨events, .threw fault⟩
  | _ => ⟨events, .exhausted⟩

/-- Shared step limit for the file host and generated script proofs. -/
def defaultFuel := 2 * maxBytes

def run (bytes : List UInt8) (host : Host) (fuel : Nat) : Except Diagnostic Outcome := do
  let program ← parse bytes
  return evaluate host fuel program

end Lemma.Script
