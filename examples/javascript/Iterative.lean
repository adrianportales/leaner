import Leaner.Source.Local.While

-- ECMAScript module SHA-256: c4cdd1ad25aa41209a3ab366777b5de52635a491f2716cef5e6650cdbb6f1808
namespace Iterative

def «factorial» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "n" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "result" true (.lit (.bigint 1)))
    (.seq (.whileDo (.bin .gt (.read "n") (.lit (.bigint 0))) (.seq (.seq (.assign "result" (.bin .mul (.read "result") (.read "n")))
    (.evaluate (.read "result")))
    (.seq (.declare "#0" false (.unary .numeric (.read "n")))
    (.seq (.assign "n" (.unary .dec (.read "n")))
    (.evaluate (.read "#0"))))))
    (.ret (.read "result")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem factorial_correct :
    While.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      102, 97, 99, 116, 111, 114, 105, 97, 108, 40, 110, 41, 32, 123, 10, 32,
      32, 32, 32, 108, 101, 116, 32, 114, 101, 115, 117, 108, 116, 32, 61, 32,
      49, 110, 59, 10, 32, 32, 32, 32, 119, 104, 105, 108, 101, 32, 40, 110,
      32, 62, 32, 48, 110, 41, 32, 123, 10, 32, 32, 32, 32, 32, 32, 32,
      32, 114, 101, 115, 117, 108, 116, 32, 42, 61, 32, 110, 59, 10, 32, 32,
      32, 32, 32, 32, 32, 32, 110, 45, 45, 59, 10, 32, 32, 32, 32, 125,
      10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 114, 101, 115, 117,
      108, 116, 59, 10, 125, 10] "factorial" "n" "result" 1 .mul .postfix «factorial» :=
  While.certify (by decide +kernel) rfl

end Iterative
