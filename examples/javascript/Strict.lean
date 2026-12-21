import Leaner.Source.Local.Equality

-- ECMAScript module SHA-256: b2ccd14f883c470d11b8a86312119509401b3fce2a888267aa1e43d667563a2c
namespace Strict

def «strict» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "left" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "right" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .strictEq (.read "left") (.read "right")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem strict_correct :
    Equality.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      115, 116, 114, 105, 99, 116, 40, 108, 101, 102, 116, 44, 32, 114, 105, 103,
      104, 116, 41, 32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110,
      32, 108, 101, 102, 116, 32, 61, 61, 61, 32, 114, 105, 103, 104, 116, 59,
      10, 125, 10] "strict" "left" "right" .strictEq «strict» :=
  Equality.certify (by decide) rfl

end Strict
