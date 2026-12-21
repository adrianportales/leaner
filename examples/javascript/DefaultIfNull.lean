import Leaner.Source.Local.Conditional

-- ECMAScript module SHA-256: c6598f95c0cee69d88995898a7c854e91cdbedeb6be3106bf1447d9b6ce3254e
namespace DefaultIfNull

def «defaultIfNull» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "value" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "fallback" true (.lit (args[1]?.getD .undefined)))
    (.ret (.choose (.bin .eq (.read "value") (.lit .null)) (.read "fallback") (.read "value")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem defaultIfNull_correct :
    Conditional.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      100, 101, 102, 97, 117, 108, 116, 73, 102, 78, 117, 108, 108, 40, 118, 97,
      108, 117, 101, 44, 32, 102, 97, 108, 108, 98, 97, 99, 107, 41, 32, 123,
      10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 118, 97, 108, 117,
      101, 32, 61, 61, 32, 110, 117, 108, 108, 32, 63, 32, 102, 97, 108, 108,
      98, 97, 99, 107, 32, 58, 32, 118, 97, 108, 117, 101, 59, 10, 125, 10] "defaultIfNull" "value" (some "fallback") (.choose (.binary .eq .first .null) .second .first) «defaultIfNull» :=
  Conditional.certify (by decide +kernel) rfl

end DefaultIfNull
