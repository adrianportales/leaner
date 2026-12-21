import Leaner.Source.Local.Fold

-- ECMAScript module SHA-256: acb3e7da54e24b3cdf6ab9ab60d2791675754603625a4ac6e9e3ddd7c66366dd
namespace Summation

def «sum» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.reserve "#actual" false) (.seq (.makeArray (.stored "#actual") (.literal args))
    (.seq (.seq (.reserve "#rest" false)
    (.makeArray (.stored "#rest") (.drop (.stored "#actual") 0)))
    (.seq (.declare "values" true (.lit .undefined))
    (.block (.seq (.declare "total" true (.lit (.bigint 0)))
    (.seq (.block (.seq (.seq (.reserve "value" false)
    (.evaluate (.read "values")))
    (.seq (.declare "#0" true (.lit (.bigint 0)))
    (.forLoop (.bin .lt (.read "#0") (.arraySize (.stored "#rest"))) (.seq (.declare "value" false (.arrayIndex (.stored "#rest") (.read "#0"))) (.block (.seq (.assign "total" (.bin .add (.read "total") (.read "value")))
    (.evaluate (.read "total"))))) (.assign "#0" (.unary .inc (.read "#0")))))))
    (.ret (.read "total")))))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem sum_correct :
    Fold.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      115, 117, 109, 40, 46, 46, 46, 118, 97, 108, 117, 101, 115, 41, 32, 123,
      10, 32, 32, 32, 32, 108, 101, 116, 32, 116, 111, 116, 97, 108, 32, 61,
      32, 48, 110, 59, 10, 32, 32, 32, 32, 102, 111, 114, 32, 40, 99, 111,
      110, 115, 116, 32, 118, 97, 108, 117, 101, 32, 111, 102, 32, 118, 97, 108,
      117, 101, 115, 41, 32, 123, 10, 32, 32, 32, 32, 32, 32, 32, 32, 116,
      111, 116, 97, 108, 32, 43, 61, 32, 118, 97, 108, 117, 101, 59, 10, 32,
      32, 32, 32, 125, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32,
      116, 111, 116, 97, 108, 59, 10, 125, 10] "sum" "values" "total" "value" 0 .add «sum» :=
  Fold.certify (by decide +kernel) rfl

end Summation
