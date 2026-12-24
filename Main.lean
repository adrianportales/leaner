import Lemma.Script.Run

/- Standalone file host. Keep parsing, execution and observation pure. -/
open Lemma.Script

private def position : List UInt8 → Nat → Nat → Nat × Nat
  | [], line, col => (line, col)
  | 226 :: 128 :: 168 :: cs, line, _ | 226 :: 128 :: 169 :: cs, line, _ => position cs (line + 1) 1
  | 13 :: 10 :: cs, line, _ => position cs (line + 1) 1
  | 13 :: cs, line, _ | 10 :: cs, line, _ => position cs (line + 1) 1
  | _ :: cs, line, col => position cs line (col + 1)

private def diagnose (path : String) (bytes : List UInt8) (e : Diagnostic) : IO UInt32 := do
  let (line, column) := position (bytes.take e.span.start) 1 1
  let (kind, status) : String × UInt32 := match e.kind with
    | .syntaxError => ("syntax error", 1)
    | .invalidUTF8 => ("invalid UTF-8", 1)
    | .unsupported => ("unsupported", 2)
    | .limit => ("resource limit", 3)
  IO.eprintln s!"{path}:{line}:{column}: {kind}: {e.message}"
  return status

-- Read once, including at most one extra byte to detect an oversized script.
private def readSource (path : String) : IO (List UInt8) :=
  IO.FS.withFile path .read fun handle => do
    let mut bytes := ByteArray.empty
    while bytes.size ≤ maxBytes do
      let block ← handle.read (USize.ofNat (maxBytes + 1 - bytes.size))
      if block.isEmpty then break
      bytes := bytes ++ block
    return bytes.data.toList

private def render : Event → Option String
  | .null => some "null\n"
  | .undefined => some "undefined\n"
  | .log n => if n.isSafeInteger then some (toString n.truncInt ++ "\n") else none
  | .string units => some (Strings.display units ++ "\n")
  | .boolean b => some (toString b ++ "\n")

private def runFile (path : String) : IO UInt32 := do
  let bytes ← readSource path
  match runFileBytes bytes .console defaultFuel with
  | .error e => diagnose path bytes e
  | .ok ⟨_, .threw fault⟩ =>
    IO.eprintln s!"{path}: uncaught {repr fault}"
    return 1
  | .ok ⟨_, .uncaught description⟩ =>
    IO.eprintln s!"{path}: uncaught {description}"
    return 1
  | .ok ⟨_, .exhausted⟩ =>
    IO.eprintln s!"{path}: execution limit"
    return 3
  | .ok ⟨events, .normal⟩ =>
    let some lines := events.mapM render | do
      IO.eprintln s!"{path}: unsupported output outside the safe integer range"
      return 2
    (← IO.getStdout).write (String.join lines).toUTF8
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["run", path] =>
    try return ← runFile path
    catch e =>
      IO.eprintln s!"{path}: {e}"
      return (66 : UInt32)
  | _ =>
    IO.eprintln "usage: lemma run FILE"
    return 64
