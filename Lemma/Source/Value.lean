import Lemma.Runtime.Number

namespace Lemma.Source

/-- Primitive values in the local execution model. An uninitialized binding
is represented separately by the environment. Lean equality preserves the
sign of zero and identifies NaNs, so it is distinct from JS strict equality. -/
inductive Value where
  | undefined
  | null
  | bool (b : Bool)
  | bigint (i : Int)
  | number (x : JS.Number)
  /-- ECMAScript strings can contain isolated surrogate code units. -/
  | string (units : List UInt16)
  deriving Repr, DecidableEq

/-- Observe exception kinds without allocating Error objects. -/
inductive Fault where
  | genericError
  | evalError
  | referenceError
  | typeError
  | rangeError
  | syntaxError
  | uriError
  deriving Repr, DecidableEq

def Fault.constructorName : Fault → String
  | .genericError => "Error"
  | .evalError => "EvalError"
  | .referenceError => "ReferenceError"
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .syntaxError => "SyntaxError"
  | .uriError => "URIError"

def Value.nullish : Value → Bool
  | .undefined | .null => true
  | _ => false

def Value.truthy : Value → Bool
  | .undefined | .null => false
  | .bool b => b
  | .bigint i => decide (i ≠ 0)
  | .number x => !x.isNaN && !x.isZero
  | .string s => !s.isEmpty

namespace BigInt

inductive Op where
  | add | sub | mul | div | rem
  deriving Repr, DecidableEq

/-- ECMA-262 2025 §6.1.6.2. The only exceptional result here is a
RangeError on a zero divisor. Division truncates towards zero. -/
def applyOp (op : Op) (x y : Int) : Except Unit Int :=
  match op with
  | .add => .ok (x + y)
  | .sub => .ok (x - y)
  | .mul => .ok (x * y)
  | .div => if y = 0 then .error () else .ok (x.tdiv y)
  | .rem => if y = 0 then .error () else .ok (x.tmod y)

end BigInt
end Lemma.Source
