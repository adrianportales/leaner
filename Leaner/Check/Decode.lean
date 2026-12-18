import Lean.Data.Json

/- Standalone W05 decoder for trusted local replay. SHA-256 uses UInt32
   addition modulo 2^32 and reads complete 512-bit blocks in big-endian
   order. A digest comparison does not establish provenance. -/
namespace Leaner.Check

private def constants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

@[inline] private def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

private def hashBlock (bytes : ByteArray) (start : Nat) (state : Array UInt32) : Array UInt32 := Id.run do
  let mut words := Array.mkEmpty 64
  for i in [:16] do
    let k := start + 4 * i
    words := words.push ((bytes[k]!.toUInt32 <<< 24) ||| (bytes[k+1]!.toUInt32 <<< 16) |||
      (bytes[k+2]!.toUInt32 <<< 8) ||| bytes[k+3]!.toUInt32)
  for i in [16:64] do
    let x := words[i-15]!
    let y := words[i-2]!
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    words := words.push (words[i-16]! + s0 + words[i-7]! + s1)
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [:64] do
    let upper := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
    let choose := (e &&& f) ^^^ (~~~e &&& g)
    let t1 := h + upper + choose + constants[i]! + words[i]!
    let lower := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    h := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + lower + majority
  return Array.zipWith (· + ·) state #[a,b,c,d,e,f,g,h]

private def sha256 (input : ByteArray) : String := Id.run do
  let mut bytes := input.push 0x80
  for _ in [:(64 - (bytes.size + 8) % 64) % 64] do
    bytes := bytes.push 0
  for i in [:8] do
    bytes := bytes.push ((input.size * 8) >>> (8 * (7-i))).toUInt8
  let mut state : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  for i in [:bytes.size:64] do
    state := hashBlock bytes i state
  let mut result := ""
  for word in state do
    for i in [:8] do
      result := result.push (Nat.digitChar ((word.toNat >>> (4 * (7-i))) % 16))
  return result

#guard sha256 "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard sha256 "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

end Leaner.Check
