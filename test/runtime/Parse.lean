import Lemma.Script.Parse

open Lemma.Script

private def readScript (s : String) := (parse s.toUTF8.data.toList).toOption

-- Parentheses preserve the enclosed span as well as the surrounding span.
example : readScript "console.log(1+2*3);" = some [
    ⟨⟨0, 19⟩, .binary ⟨12, 17⟩ .add (.literal ⟨12, 13⟩ 1)
      (.binary ⟨14, 17⟩ .mul (.literal ⟨14, 15⟩ 2) (.literal ⟨16, 17⟩ 3))⟩] := by decide +kernel

example : readScript "console.log((1+2)*3);" = some [
    ⟨⟨0, 21⟩, .binary ⟨12, 19⟩ .mul
      (.group ⟨12, 17⟩ (.binary ⟨13, 16⟩ .add (.literal ⟨13, 14⟩ 1) (.literal ⟨15, 16⟩ 2)))
      (.literal ⟨18, 19⟩ 3)⟩] := by decide +kernel

example : readScript "console.log(1+2+3);" = some [
    ⟨⟨0, 19⟩, .binary ⟨12, 17⟩ .add
      (.binary ⟨12, 15⟩ .add (.literal ⟨12, 13⟩ 1) (.literal ⟨14, 15⟩ 2))
      (.literal ⟨16, 17⟩ 3)⟩] := by decide +kernel

private def errorAt (input : List UInt8) : Option (ErrorKind × Nat) :=
  match parse input with
  | .error e => some (e.kind, e.span.start)
  | .ok _ => none

private def issue (s : String) := errorAt s.toUTF8.data.toList
example : issue "console.log((1);" = some (.syntaxError, 15) := by decide +kernel
example : issue "console.log(1*);" = some (.syntaxError, 14) := by decide +kernel
example : issue "console.log(1);)" = some (.syntaxError, 15) := by decide +kernel
example : issue "console.log(1); console.log( " = some (.syntaxError, 29) := by decide +kernel
example : issue "console.log(1,2);" = some (.unsupported, 13) := by decide +kernel
example : issue "console.log(1)" = some (.unsupported, 14) := by decide +kernel
example : issue "console.log(1**2);" = some (.unsupported, 13) := by decide +kernel
example : issue "console.log(0xff);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log(012);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log(1234567890);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.logger(1);" = some (.unsupported, 8) := by decide +kernel
example : issue "console.log(é);" = some (.unsupported, 12) := by decide +kernel
example : errorAt [32, 0xff] = some (.invalidUTF8, 1) := by decide +kernel
example : errorAt [0xc0, 0x80] = some (.invalidUTF8, 0) := by decide +kernel
example : errorAt [0xe2, 0x82] = some (.invalidUTF8, 0) := by decide +kernel
example : errorAt [0xed, 0xa0, 0x80] = some (.invalidUTF8, 0) := by decide +kernel
example : issue "console.log(.5);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log(1.5);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log(+1);" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log();" = some (.unsupported, 12) := by decide +kernel
example : issue "console.log(1 2);" = some (.syntaxError, 14) := by decide +kernel
example : issue "1+2;" = some (.unsupported, 0) := by decide +kernel
example : issue "console.log(1);console.log(2);" = none := by decide +kernel

-- The host requires explicit semicolons. A line break before a new call
-- can make omission valid in ECMAScript. A space on the same line cannot.
example : issue "console.log(1)\nconsole.log(2);" = some (.unsupported, 15) := by decide +kernel
example : issue "console.log(1)\r\n \tconsole.log(2);" = some (.unsupported, 18) := by decide +kernel
example : issue "console.log(1) console.log(2);" = some (.syntaxError, 15) := by decide +kernel

example : readScript "#!lemma\n// preface\n/* block */;{}" = some [] := by decide +kernel
example : issue "/* unterminated" = some (.syntaxError, 0) := by decide +kernel
example : issue "console.log(1)/*\n*/console.log(2);" = some (.unsupported, 19) := by decide +kernel
example : errorAt [47, 47, 255] = some (.invalidUTF8, 0) := by decide +kernel

-- A Unicode escape denotes one code point. Its source span still counts
-- the original bytes. IdentifierPart includes digits and the join controls.
private def lexKinds (s : String) :=
  (tokenize s.toUTF8.data.toList).toOption.map fun ts => ts.map fun t => (t.kind, t.span)

example : lexKinds "\\u0061\\u{30}" =
    some [(.ident "a0", ⟨0, 12⟩), (.eof, ⟨12, 12⟩)] := by decide +kernel
example : lexKinds "𐐀\\u200Cβ" =
    some [(.ident "𐐀\u200cβ", ⟨0, 12⟩), (.eof, ⟨12, 12⟩)] := by decide +kernel
example : issue "\\u{23}!" = some (.syntaxError, 0) := by decide +kernel
example : issue "#\\u0021" = some (.syntaxError, 1) := by decide +kernel
example : lexKinds "#\\u0061" =
    some [(.privateName "a", ⟨0, 7⟩), (.eof, ⟨7, 7⟩)] := by decide +kernel
example : issue "#\\u0061" = some (.syntaxError, 0) := by decide +kernel
example : issue "a\\u002D" = some (.syntaxError, 1) := by decide +kernel
example : issue "\\u{30}" = some (.syntaxError, 0) := by decide +kernel
example : issue "\\u{110000}" = some (.syntaxError, 0) := by decide +kernel
example : issue "\\uD800\\uDC00" = some (.syntaxError, 0) := by decide +kernel
example : issue "\\u{}" = some (.syntaxError, 0) := by decide +kernel
example : issue "\\u00g1" = some (.syntaxError, 0) := by decide +kernel
example : issue "\\u200D" = some (.syntaxError, 0) := by decide +kernel
