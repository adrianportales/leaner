import Leaner.Source.Local.Branch

-- ECMAScript module SHA-256: a54a0436a686fb15c824a2f1b8f188404e8ade9cfbe9a1ed58ae56f06203ae03
namespace SafeDivide

def «safeDivide» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "numerator" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "denominator" true (.lit (args[1]?.getD .undefined)))
    (.seq (.branch (.bin .strictEq (.read "denominator") (.lit (.bigint 0))) (.ret (.lit (.bigint 0))) .skip)
    (.ret (.bin .div (.read "numerator") (.read "denominator"))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem safeDivide_correct :
    Branch.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      115, 97, 102, 101, 68, 105, 118, 105, 100, 101, 40, 110, 117, 109, 101, 114,
      97, 116, 111, 114, 44, 32, 100, 101, 110, 111, 109, 105, 110, 97, 116, 111,
      114, 41, 32, 123, 10, 32, 32, 32, 32, 105, 102, 32, 40, 100, 101, 110,
      111, 109, 105, 110, 97, 116, 111, 114, 32, 61, 61, 61, 32, 48, 110, 41,
      32, 123, 10, 32, 32, 32, 32, 32, 32, 32, 32, 114, 101, 116, 117, 114,
      110, 32, 48, 110, 59, 10, 32, 32, 32, 32, 125, 10, 32, 32, 32, 32,
      114, 101, 116, 117, 114, 110, 32, 110, 117, 109, 101, 114, 97, 116, 111, 114,
      32, 47, 32, 100, 101, 110, 111, 109, 105, 110, 97, 116, 111, 114, 59, 10,
      125, 10] "safeDivide" "numerator" "denominator" .early (.choose .strictEq .second (.lit 0) (.lit 0) (.binary .div .first .second)) «safeDivide» :=
  Branch.certify (by decide) rfl

end SafeDivide
