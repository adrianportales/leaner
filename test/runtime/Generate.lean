import Leaner.Script.Syntax

/- Emit data as numeric literals only. The expectation is supplied by
the caller. This tool has no dependency on the parser or evaluator. -/
open Leaner.Script

def main (args : List String) : IO UInt32 := do
  let [source, expected] := args | do
    IO.eprintln "usage: Generate.lean SCRIPT EXPECTED"
    return 64
  let bytes ← IO.FS.readBinFile source
  if bytes.size > maxBytes then
    IO.eprintln "source limit exceeded"
    return 1
  let line ← IO.FS.readFile expected
  let some n := line.trim.toNat? | do
    IO.eprintln "expected one safe integer followed by LF"
    return 1
  if line != toString n ++ "\n" || n ≥ 2^53 then
    IO.eprintln "expected one safe integer followed by LF"
    return 1
  IO.println "import Leaner.Script.Proofs\n\nopen Leaner.Script\n"
  IO.println "theorem HelloProof.result :"
  IO.println s!"    Executes {bytes.data.toList.map UInt8.toNat} .console [.log (.ofNat {n})] :="
  IO.println "  run_sound (fuel := defaultFuel) (by decide +kernel)"
  return 0
