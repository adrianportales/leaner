import Leaner.Source.Trig

open JS.Number Leaner.Source.Trig

-- Directed high-precision references for hard reductions and signed axes.
example : sin (ofBits 0x400921fb54442d18) =
    ofBits 0x3ca1a62633145c07 := by decide +kernel
example : cos (ofBits 0x3ff921fb54442d18) =
    ofBits 0x3c91a62633145c07 := by decide +kernel
example : tan (ofBits 0x3ff921fb54442d18) =
    ofBits 0x434d02967c31cdb5 := by decide +kernel
example : sin (ofBits 0x7fefffffffffffff) =
    ofBits 0x3f7452fc98b34e97 := by decide +kernel
-- A 2^849-scale argument within 5e-19 radians of an odd multiple of π/2.
example : cos (ofBits 0x7506ac5b262ca1ff) =
    ofBits 0xbc214ae72e6ba22f := by decide +kernel
example : tan (ofBits 0x7506ac5b262ca1ff) =
    ofBits 0xc3bd9ba9a7975636 := by decide +kernel
example : asin (ofInt (-1)) = ofBits 0xbff921fb54442d18 := by decide +kernel
example : acos (ofInt (-1)) = ofBits 0x400921fb54442d18 := by decide +kernel
example : atan negInf = ofBits 0xbff921fb54442d18 := by decide +kernel
example : atan2 negZero negZero = ofBits 0xc00921fb54442d18 := by decide +kernel
example : atan2 negInf negInf = ofBits 0xc002d97c7f3321d2 := by decide +kernel
-- atan(t) falls just below t at a positive subnormal midpoint.
example : atan2 (ofBits 3) (ofNat 2) = ofBits 1 := by decide +kernel

private def unary : List (JS.Number → JS.Number) := [sin, cos, tan, atan, asin, acos]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trim.splitOn " " with
    | [n] =>
      let x := ofBits n.toNat!
      IO.println (String.intercalate " " (unary.map fun f => toString (f x).toBits))
    | [y, x] => IO.println (atan2 (ofBits y.toNat!) (ofBits x.toNat!)).toBits
    | _ => throw (IO.userError "expected one or two binary64 words")
