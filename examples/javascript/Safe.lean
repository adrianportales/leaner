import Leaner.Source.Local.Predicate
import Leaner.Source.Local.Conditional

-- ECMAScript module SHA-256: 001175a0fe8e1000d477b066e7d23592dc8d0de6e43901a5bcc01e2be69baefa
namespace Safe

def «quotient» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "a" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "b" true (.lit (args[1]?.getD .undefined)))
    (.ret (.choose (.bin .strictEq (.read "b") (.lit (.bigint 0))) (.lit (.bigint 0)) (.bin .div (.read "a") (.read "b"))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem quotient_correct :
    Predicate.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      113, 117, 111, 116, 105, 101, 110, 116, 40, 97, 44, 32, 98, 41, 32, 123,
      10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 98, 32, 61, 61,
      61, 32, 48, 110, 32, 63, 32, 48, 110, 32, 58, 32, 97, 32, 47, 32,
      98, 59, 10, 125, 10] "quotient" (.choose .strictEq .second (.lit 0) (.lit 0) (.binary .div .first .second)) «quotient» :=
  Predicate.certify (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem quotient_conditional_correct :
    Conditional.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      113, 117, 111, 116, 105, 101, 110, 116, 40, 97, 44, 32, 98, 41, 32, 123,
      10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 98, 32, 61, 61,
      61, 32, 48, 110, 32, 63, 32, 48, 110, 32, 58, 32, 97, 32, 47, 32,
      98, 59, 10, 125, 10] "quotient" "a" (some "b") (.choose (.binary .strictEq .second (.bigint 0)) (.bigint 0) (.binary .div .first .second)) «quotient» :=
  Conditional.certify (by decide +kernel) rfl

end Safe
