import Lemma.Script.Functions
import Test262Sources

/- One response per Script variant. This probe never evaluates a test or
   its harness. The conformance driver runs eligible cases in fresh realms. -/
open Lemma.Script

private def probe (bytes : List UInt8) : String :=
  match parseFile bytes with
  | .ok _ => "accepted"
  | .error e => match e.kind with
    | .syntaxError => "syntax-error"
    | .invalidUTF8 => "invalid-utf8"
    | .unsupported => "unsupported"
    | .limit => "limit"

def main (args : List String) : IO Unit := do
  let readSource ← Test262Sources.reader args
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let [mode, path] := (line.dropRight 1).splitOn "\t"
      | throw <| IO.userError "expected a mode and file"
    let data ← readSource path
    let prefixBytes := if mode == "strict" then "\"use strict\";\n".toUTF8 else ByteArray.empty
    IO.println (probe (prefixBytes ++ data).data.toList)
