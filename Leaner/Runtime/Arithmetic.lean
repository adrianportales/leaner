import Leaner.Runtime.Binary64

/-!
Number operations for scalar values, following ECMA-262 §6.1.6.1.
Finite operations form the exact result in subnormal units before rounding.
-/
namespace JS.Number

def neg : Number → Number
  | .nan => .nan
  | .infinity s => .infinity (!s)
  | .finite s m => .finite (!s) m

def add : Number → Number → Number
  | .nan, _ | _, .nan => .nan
  | .infinity s, .infinity t => if s = t then .infinity s else .nan
  | .infinity s, _ | _, .infinity s => .infinity s
  | .finite s a, .finite t b =>
    if s && t && a.val == 0 && b.val == 0 then negZero
    else fromUnits (signed s (units a.val) + signed t (units b.val))

def sub (x y : Number) : Number := add x (neg y)

def mul : Number → Number → Number
  | .nan, _ | _, .nan => .nan
  | .infinity s, .infinity t => .infinity (s != t)
  | .infinity s, .finite t m | .finite t m, .infinity s =>
    if m.val = 0 then .nan else .infinity (s != t)
  | .finite s a, .finite t b =>
    roundUnits (s != t) (units a.val * units b.val) scale

def div : Number → Number → Number
  | .nan, _ | _, .nan | .infinity _, .infinity _ => .nan
  | .infinity s, .finite t _ => .infinity (s != t)
  | .finite s _, .infinity t => .finite (s != t) 0
  | .finite s a, .finite t b =>
    if b.val = 0 then
      if a.val = 0 then .nan else .infinity (s != t)
    else roundUnits (s != t) (units a.val * scale) (units b.val)

/-- JS remainder truncates the exact quotient toward zero. Taking the modulus
of magnitudes preserves the dividend's sign even for an exact multiple. -/
def rem : Number → Number → Number
  | .nan, _ | _, .nan | .infinity _, _ => .nan
  | x, .infinity _ => x
  | .finite s a, .finite _ b =>
    if b.val = 0 then .nan else roundUnits s (units a.val % units b.val) 1

/-- With one canonical NaN and distinct signed zeros, structural equality
coincides with Object.is on Number values. -/
def sameValue (x y : Number) : Bool := decide (x = y)

def strictEq (x y : Number) : Bool :=
  !x.isNaN && !y.isNaN && ((x.isZero && y.isZero) || sameValue x y)

/-- The exponent and fraction together are monotone on positive magnitudes.
Sign reflection leaves both zeros with the same ordering key. -/
def orderKey : Number → Int
  | .nan => 0
  | .infinity s => signed s 0x7ff0000000000000
  | .finite s m => signed s m.val

/-- Operator results. All four relational operators are false for NaN. -/
def lt (x y : Number) : Bool :=
  !x.isNaN && !y.isNaN && decide (x.orderKey < y.orderKey)

def le (x y : Number) : Bool :=
  !x.isNaN && !y.isNaN && decide (x.orderKey ≤ y.orderKey)

def gt (x y : Number) : Bool := lt y x
def ge (x y : Number) : Bool := le y x

/-- Compare the exact finite values in units of the least positive subnormal.
NaN is unordered, so negating a strict comparison would be incorrect. -/
private def compareInt (x : Number) (i : Int) (rel : Int → Int → Bool)
    (negativeInfinity : Bool) : Bool :=
  match x with
  | .nan => false
  | .infinity s => s == negativeInfinity
  | .finite s m => rel (signed s (units m.val)) (i * (scale : Int))

def ltInt (x : Number) (i : Int) : Bool := compareInt x i (· < ·) true
def leInt (x : Number) (i : Int) : Bool := compareInt x i (· ≤ ·) true
def gtInt (x : Number) (i : Int) : Bool := compareInt x i (· > ·) false
def geInt (x : Number) (i : Int) : Bool := compareInt x i (· ≥ ·) false

end JS.Number
