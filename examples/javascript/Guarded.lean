import Leaner.Source.Local.Conditional

-- ECMAScript module SHA-256: a46c061ffe5cbfd3f8c3c1eed29f9c475cd0697f4a60c7f4c37328c69ed0f1ea
namespace Guarded

def «guarded» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "divisor" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "amount" true (.lit (args[1]?.getD .undefined)))
    (.ret (.andThen (.read "divisor") (.bin .div (.read "amount") (.read "divisor"))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem guarded_correct :
    Conditional.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      103, 117, 97, 114, 100, 101, 100, 40, 100, 105, 118, 105, 115, 111, 114, 44,
      32, 97, 109, 111, 117, 110, 116, 41, 32, 123, 10, 32, 32, 32, 32, 114,
      101, 116, 117, 114, 110, 32, 100, 105, 118, 105, 115, 111, 114, 32, 38, 38,
      32, 97, 109, 111, 117, 110, 116, 32, 47, 32, 100, 105, 118, 105, 115, 111,
      114, 59, 10, 125, 10] "guarded" "divisor" (some "amount") (.binary .andThen .first (.binary .div .second .first)) «guarded» :=
  Conditional.certify (by decide +kernel) rfl

end Guarded
