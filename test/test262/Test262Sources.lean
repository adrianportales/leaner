import Lemma.Script.Syntax

namespace Test262Sources
open Lemma.Script

-- The full inventory reuses one byte buffer across modes and includes.
-- Focused tests can still send paths, with the same oversize sentinel.
abbrev Reader := String → IO ByteArray

-- Test262 mandates this exact prefix for the test only, never its includes.
def script (mode : String) (data : ByteArray) : List UInt8 :=
  let bytes := if mode == "strict" then "\"use strict\";\n".toUTF8 ++ data else data
  bytes.data.toList

def reader : List String → IO Reader
  | [] => pure fun path =>
    IO.FS.withFile path .read fun file => file.read (maxBytes + 1).toUSize
  | ["--sources", path] => do
    let data ← IO.FS.readBinFile path
    return fun ref => do
      let [some start, some size] := (ref.splitOn ":").map String.toNat?
        | throw (IO.userError "invalid source range")
      if start + size > data.size then throw (IO.userError "truncated source buffer")
      return data.extract start (start + min size (maxBytes + 1))
  | _ => throw (IO.userError "expected no arguments or --sources FILE")

end Test262Sources
