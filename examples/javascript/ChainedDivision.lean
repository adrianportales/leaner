import Leaner.Source.Local.Fold

-- ECMAScript module SHA-256: e4db1ad3e88859d86df287ecbb66a6c559a096679192da7d359fd48d68249987
namespace ChainedDivision

def «divideBy» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.reserve "#actual" false) (.seq (.makeArray (.stored "#actual") (.literal args))
    (.seq (.seq (.reserve "#rest" false)
    (.makeArray (.stored "#rest") (.drop (.stored "#actual") 0)))
    (.seq (.declare "divisors" true (.lit .undefined))
    (.block (.seq (.declare "result" true (.lit (.bigint 100)))
    (.seq (.block (.seq (.seq (.reserve "divisor" false)
    (.evaluate (.read "divisors")))
    (.seq (.declare "#0" true (.lit (.bigint 0)))
    (.forLoop (.bin .lt (.read "#0") (.arraySize (.stored "#rest"))) (.seq (.declare "divisor" false (.arrayIndex (.stored "#rest") (.read "#0"))) (.block (.seq (.assign "result" (.bin .div (.read "result") (.read "divisor")))
    (.evaluate (.read "result"))))) (.assign "#0" (.unary .inc (.read "#0")))))))
    (.ret (.read "result")))))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem divideBy_correct :
    Fold.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      100, 105, 118, 105, 100, 101, 66, 121, 40, 46, 46, 46, 100, 105, 118, 105,
      115, 111, 114, 115, 41, 32, 123, 10, 32, 32, 32, 32, 108, 101, 116, 32,
      114, 101, 115, 117, 108, 116, 32, 61, 32, 49, 48, 48, 110, 59, 10, 32,
      32, 32, 32, 102, 111, 114, 32, 40, 99, 111, 110, 115, 116, 32, 100, 105,
      118, 105, 115, 111, 114, 32, 111, 102, 32, 100, 105, 118, 105, 115, 111, 114,
      115, 41, 32, 123, 10, 32, 32, 32, 32, 32, 32, 32, 32, 114, 101, 115,
      117, 108, 116, 32, 47, 61, 32, 100, 105, 118, 105, 115, 111, 114, 59, 10,
      32, 32, 32, 32, 125, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110,
      32, 114, 101, 115, 117, 108, 116, 59, 10, 125, 10] "divideBy" "divisors" "result" "divisor" 100 .div «divideBy» :=
  Fold.certify (by decide +kernel) rfl

end ChainedDivision
