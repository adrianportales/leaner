import Leaner.Source.Casing

/-! Produce the offline comparison stream for casing.mjs. -/
open Leaner.Source.Casing

private def units (cp : Nat) : List UInt16 :=
  if cp < 0x10000 then [cp.toUInt16]
  else [((cp - 0x10000) / 1024 + 0xd800).toUInt16, (cp % 1024 + 0xdc00).toUInt16]

-- Each result starts with one byte holding its length in code units,
-- followed by little-endian UTF-16 to preserve unpaired surrogates.
private def record (data : ByteArray) (s : List UInt16) : ByteArray := Id.run do
  let mut bytes := data.push s.length.toUInt8
  for unit in s do
    bytes := (bytes.push unit.toUInt8).push (unit >>> 8).toUInt8
  return bytes

def main : IO Unit := do
  let out ← IO.getStdout
  let mut bytes := ByteArray.empty
  for cp in [:0x110000] do
    let p := units cp
    bytes := record bytes (toUpperCase p)
    bytes := record bytes (toLowerCase p)
    bytes := record bytes (toLowerCase (p ++ [0x3a3]))
    bytes := record bytes (toLowerCase (0x41 :: p ++ [0x3a3]))
    bytes := record bytes (toLowerCase (0x41 :: 0x3a3 :: p))
    bytes := record bytes (toLowerCase (0x41 :: 0x3a3 :: p ++ [0x41]))
    if 0xd800 ≤ cp && cp < 0xe000 then
      let mixed := [0xd800, cp.toUInt16, 0xd801, 0xdc00, cp.toUInt16, 0x3a3, 0xdfff]
      bytes := record bytes (toUpperCase mixed)
      bytes := record bytes (toLowerCase mixed)
    if bytes.size ≥ 8192 then
      out.write bytes
      bytes := ByteArray.empty
  out.write bytes
