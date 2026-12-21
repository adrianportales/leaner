import Leaner.Source.Elementary

open JS.Number Leaner.Source.Elementary

-- Extreme inputs, near-zero cancellation and range reduction.
example : log2 (ofBits 1) = ofInt (-1074) := by decide +kernel
example : log10 (ofNat 1000) = ofNat 3 := by decide +kernel
example : log1p (ofBits 0xbfefffffffffffff) =
    ofBits 0xc0425e4f7b2737fa := by decide +kernel
example : exp (ofInt (-745)) = ofBits 1 := by decide +kernel
example : expm1 (ofBits 1) = ofBits 1 := by decide +kernel
example : cbrt (ofBits 1) = ofBits 0x2990000000000000 := by decide +kernel
example : hypot [ofBits 3, ofBits 4] = ofBits 5 := by decide +kernel
example : hypot [ofBits 0x7fefffffffffffff, ofBits 0x7fefffffffffffff] =
    posInf := by decide +kernel
example : acosh (ofNat 1) = zero := by decide +kernel
example : atanh (ofInt (-1)) = negInf := by decide +kernel

-- Exact Pythagorean triples with odd hypotenuses just beyond 2^53.
-- These midpoints round in opposite directions.
example : hypot [ofNat 6755399441055747, ofNat 9007199254740996] =
    ofNat 11258999068426244 := by decide +kernel
example : hypot [ofNat 6755399441055753, ofNat 9007199254741004] =
    ofNat 11258999068426256 := by decide +kernel

-- Independently rounded MPFR references near cancellation and overflow.
example : acosh (ofBits 0x3ff0000000000001) =
    ofBits 0x3e56a09e667f3bcc := by decide +kernel
example : asinh (ofBits 0x7fefffffffffffff) =
    ofBits 0x408633ce8fb9f87e := by decide +kernel
example : cosh (ofNat 710) = ofBits 0x7fe3e21a464507f9 := by decide +kernel
example : sinh (ofNat 710) = ofBits 0x7fe3e21a464507f9 := by decide +kernel

private def unary : List (JS.Number → JS.Number) :=
  [exp, log, expm1, log1p, log2, log10, cbrt, sinh, cosh, tanh, asinh, acosh, atanh]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trim.splitOn " " with
    | ["u", n] =>
      let x := ofBits n.toNat!
      IO.println (String.intercalate " " (unary.map fun f => toString (f x).toBits))
    | "h" :: ns => IO.println (hypot (ns.map fun n => ofBits n.toNat!)).toBits
    | _ => throw (IO.userError "expected u and one word or h and a list of words")
