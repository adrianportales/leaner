import Leaner.Source.Power

open JS.Number Leaner.Source.Power

-- Binary64 ties, including one reached through a non-integral exponent.
example : pow (ofNat 3) (ofNat 34) = ofNat (3^34) := rfl
example : pow (ofNat 81) (ofBits 0x4021000000000000) = ofNat (3^34) := by decide +kernel
example : pow (ofNat 2) (ofInt (-1075)) = zero := by decide +kernel
example : pow (ofInt (-2)) (ofInt (-1075)) = negZero := by decide +kernel
example : pow (ofNat 2) (ofInt (-1074)) = ofBits 1 := by decide +kernel
example : pow (ofBits 1) (ofBits 0x3fe0000000000000) =
    ofBits 0x1e60000000000000 := by decide +kernel

-- A one-word divergence from V8 12.4. The real result is √2.
example : pow (ofBits 0x3fe0000000000000) (ofBits 0xbfe0000000000000) =
    ofBits 0x3ff6a09e667f3bcd := by decide +kernel

-- Read pairs of unsigned binary64 words, emit one result per line.
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [base, exponent] := line.trim.splitOn " "
      | throw (IO.userError "expected two decimal words")
    let result := pow (ofBits base.toNat!) (ofBits exponent.toNat!)
    IO.println result.toBits
