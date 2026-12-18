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

open Lean

private def check (b : Bool) : Except String Unit := if b then .ok () else .error "invalid field"

def maxBytes := 1048576
private def maxDepth := 8

-- Bound nesting and collection sizes before entering the general JSON parser.
-- No schema field can contain a JSON escape, literal number or non-ASCII byte.
private def preflight (wire : String) : Bool := Id.run do
  let mut quoted := false
  let mut sizes : List Nat := []
  for byte in wire.toUTF8.data do
    let c := Char.ofNat byte.toNat
    if c == '"' then
      quoted := !quoted
    else if quoted then
      unless c.isAlphanum || "./_-".contains c do return false
    else if c == '{' || c == '[' then
      if sizes.length == maxDepth then return false
      sizes := 1 :: sizes
    else if c == '}' || c == ']' then
      if sizes.isEmpty then return false
      sizes := sizes.tail
    else if c == ',' then
      let n :: rest := sizes | return false
      if n == 256 then return false
      sizes := (n + 1) :: rest
    else if c != ':' then
      return false
  return !quoted && sizes.isEmpty

-- The JSON parser collapses duplicate keys, so require a byte-for-byte
-- round trip in ascending key order. Preflight excludes escapable strings.
private def render : Nat → Json → String
  | _, .str s => "\"" ++ s ++ "\""
  | n+1, .arr items => "[" ++ String.intercalate "," (items.toList.map (render n)) ++ "]"
  | n+1, .obj fields =>
    let entries := fields.fold (fun acc key v =>
      ("\"" ++ key ++ "\":" ++ render n v) :: acc) []
    "{" ++ String.intercalate "," entries.reverse ++ "}"
  | _, _ => ""

private def fields (j : Json) (expected : List String) : Except String Unit := do
  let obj ← j.getObj?
  check ((obj.fold (fun acc k _ => k :: acc) []).reverse == expected)

private def text (j : Json) (name : String) : Except String String :=
  (j.getObjValD name).getStr?

private def items (j : Json) (name : String) : Except String (Array Json) :=
  (j.getObjValD name).getArr?

private def strings (j : Json) (name : String) : Except String (Array String) := do
  (← items j name).mapM fun v => v.getStr?

private def sorted (j : Json) (name : String) (keys : List String)
    (byKey := "path") : Except String (Array Json) := do
  let values ← items j name
  let mut last := ""
  for v in values do
    fields v keys
    let key ← text v byKey
    check (last < key)
    last := key
  return values

private def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

private def digest (j : Json) (name : String) : Except String String := do
  let value ← text j name
  check (value.length == 64 && value.all isHex)
  return value

private def jsText (j : Json) (name : String) : Except String String := do
  let s ← text j name
  check (s.length ≤ 16384 && s.length % 4 == 0 && s.all isHex)
  return s

private def checkFile (file : Json) : Except String Unit := do
  let s ← text file "bytes"
  check (s.length ≤ 131072 && s.length % 2 == 0 && s.all isHex)
  let nibble := fun (b : UInt8) => if b ≤ 57 then b - 48 else b - 87
  let hex := s.toUTF8
  let mut raw := ByteArray.emptyWithCapacity (hex.size / 2)
  for i in [:hex.size:2] do
    raw := raw.push (16 * nibble hex[i]! + nibble hex[i+1]!)
  check ((← digest file "digest") == sha256 raw)
  let bom := s.startsWith "efbbbf"
  check ((← text file "encoding") == (if bom then "utf8-bom" else "utf8"))
  check (String.fromUTF8? raw).isSome

private def validSegment (segment : String) : Bool := Id.run do
  if segment.isEmpty || segment.endsWith "." then return false
  let base := (segment.splitOn ".").headD "" |>.toLower
  if ["con", "prn", "aux", "nul"].contains base then return false
  if base.length == 4 && (base.startsWith "com" || base.startsWith "lpt") &&
    "123456789".contains base.back then return false
  return segment.all fun c => c.isAlphanum || "._-".contains c

private def checkNamespace (ids : Array String) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for id in ids do
    check (id.length ≤ 240 && (id.splitOn "/").all validSegment)
    check (!seen.contains id.toLower)
    seen := seen.insert id.toLower
  for id in seen do
    let mut parent := ""
    for c in id.toList do
      if c == '/' then check (!seen.contains parent)
      parent := parent.push c

private def checkTools (envelope tools : Json) : Except String Unit := do
  fields tools ["adapter", "compiler", "host", "libraries"]
  let mut deps := #[← digest tools "adapter", ← digest tools "compiler", ← digest tools "host"]
  let libraries ← sorted tools "libraries" ["digest", "path"]
  check (!libraries.isEmpty)
  let mut paths := #[]
  for lib in libraries do
    paths := paths.push (← text lib "path")
    deps := deps.push (← digest lib "digest")
  checkNamespace paths
  check ((← strings envelope "dependencies") == deps)

private def checkEdges (p : Json) (kinds : Std.HashMap String String) : Except String Unit := do
  let roots ← strings p "roots"
  check (roots.contains (← text p "entry"))
  check ((Std.HashSet.ofArray roots).size == roots.size)
  for root in roots do check (kinds.get? root == some "module")
  let configs ← strings p "configs"
  check ((Std.HashSet.ofArray configs).size == configs.size)
  for cfg in configs do check (kinds.get? cfg == some "config")
  for (path, kind) in kinds do
    if kind == "config" then check (configs.contains path)
  -- Module cycles are data. Only their endpoints and specifiers are checked.
  for edge in ← items p "edges" do
    fields edge ["from", "specifier", "to"]
    check (kinds.get? (← text edge "from") == some "module")
    check (kinds.get? (← text edge "to") == some "module")
    check (!(← jsText edge "specifier").isEmpty)

private def checkPaths (p : Json) : Except String Unit := do
  let mut ids := #[]
  let mut kinds : Std.HashMap String String := {}
  for file in ← sorted p "files" ["bytes", "digest", "encoding", "kind", "path"] do
    let path ← text file "path"
    let kind ← text file "kind"
    check (["module", "config", "lock", "package", "declaration"].contains kind)
    checkFile file
    kinds := kinds.insert path kind
    ids := ids.push path
  let mut aliases : Std.HashMap String String := {}
  for alias in ← sorted p "aliases" ["path", "target"] do
    let path ← text alias "path"
    aliases := aliases.insert path (← text alias "target")
    ids := ids.push path
  for probe in ← sorted p "probes" ["path", "state"] do
    let path ← text probe "path"
    if kinds.contains path then
      check ((← text probe "state") == "present")
    else
      check ((← text probe "state") == "missing")
      ids := ids.push path
  checkNamespace ids
  -- Any alias chain still in the alias table after N steps must contain a cycle.
  for (_, target) in aliases do
    let mut path := target
    for _ in [:aliases.size] do
      let some next := aliases.get? path | break
      path := next
    check (kinds.contains path)
  for binding in ← sorted p "runtime" ["path", "value"] do
    let path ← text binding "path"
    check (kinds.contains path || aliases.contains path)
    let _ ← jsText binding "value"
  checkEdges p kinds

private def checkPayload (envelope p : Json) : Except String Unit := do
  fields p ["aliases", "case", "configs", "edges", "entry", "environment", "files", "probes",
    "profile", "roots", "runtime", "symlinks", "tools"]
  check ((← text p "case") == "sensitive")
  check ((← text p "profile") == "ts5.9.3-strict-es2022-esnext-bundler")
  check ((← text p "symlinks") == "reject")
  for binding in ← sorted p "environment" ["name", "value"] "name" do
    let name ← text binding "name"
    check (name.length ≤ 128 && !name.front.isDigit)
    check (name.all fun c => c.isUpper || c.isDigit || c == '_')
    let _ ← jsText binding "value"
  checkTools envelope (p.getObjValD "tools")
  checkPaths p

/-- Decode exactly one canonical ProjectSnapshot/1.0 envelope or refuse it. -/
def decode (bytes : ByteArray) : Except String Json := do
  check (bytes.size ≤ maxBytes)
  let some wire := String.fromUTF8? bytes | throw "invalid UTF8"
  check (preflight wire)
  let j ← Json.parse wire
  check (wire == render maxDepth j)
  fields j ["dependencies", "digest", "family", "length", "major", "minor", "payload", "producer", "request"]
  check ((← text j "family") == "ProjectSnapshot")
  check ((← text j "major") == "1" && (← text j "minor") == "0")
  let p := j.getObjValD "payload"
  let content := (render maxDepth p).toUTF8
  check ((← text j "length") == toString content.size)
  let producer ← digest j "producer"
  let hash ← digest j "digest"
  check ((← digest j "request") == sha256 ("ProjectSnapshot/1.0\n" ++ producer ++ "\n" ++ hash).toUTF8)
  check (hash == sha256 content)
  checkPayload j p
  return j

end Leaner.Check

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then return 2
  for path in args do
    let bytes ← IO.FS.withFile path .read fun handle => do
      let mut raw := ByteArray.empty
      while raw.size ≤ Leaner.Check.maxBytes do
        let block ← handle.read (min 65536 (Leaner.Check.maxBytes + 1 - raw.size)).toUSize
        if block.isEmpty then break
        raw := raw ++ block
      return raw
    IO.println (if (Leaner.Check.decode bytes).isOk then "accept" else "reject")
  return 0
