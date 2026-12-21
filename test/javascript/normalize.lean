import Leaner.Source.Normalize

/-! Emit all four normalizations as length-prefixed little-endian UTF-16.
See normalize.mjs for the matching Unicode and Node comparisons. -/
open Leaner.Source.Normalize

-- Form arguments are case-sensitive even for an empty receiver.
example : apply [] (.string [0x6e, 0x66, 0x63]) = .error .rangeError := rfl
example : apply [0xc5] (.string [0x4e, 0x46, 0x44]) = .ok (.string [0x41, 0x30a]) := rfl
example : apply [0xa0] (.string [0x4e, 0x46, 0x4b, 0x43]) = .ok (.string [0x20]) := rfl
example : apply [0x212b] (.string [0x4e, 0x46, 0x4b, 0x44]) =
    .ok (.string [0x41, 0x30a]) := rfl

private def units (cp : Nat) : List UInt16 :=
  if cp < 0x10000 then [cp.toUInt16]
  else [((cp - 0x10000) / 1024 + 0xd800).toUInt16, (cp % 1024 + 0xdc00).toUInt16]

private def record (data : ByteArray) (n : UInt16) : ByteArray :=
  (data.push n.toUInt8).push (n >>> 8).toUInt8

private def emit (out : IO.FS.Stream) (data : ByteArray) (s : List UInt16) : IO ByteArray := do
  let mut bytes := data
  for form in [Form.nfc, .nfd, .nfkc, .nfkd] do
    let result := normalize form s
    if result.length > 65535 then throw (IO.userError "fixture result too long")
    bytes := (result.foldl record (record bytes result.length.toUInt16))
  if bytes.size < 8192 then return bytes
  out.write bytes
  return ByteArray.empty

def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  let mut bytes := ByteArray.empty
  for cp in [:0x110000] do
    bytes ← emit out bytes (units cp)
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let s := if line.trim.isEmpty then [] else
      (line.trim.splitOn " ").map (fun token => token.toNat!.toUInt16)
    bytes ← emit out bytes s
  out.write bytes
