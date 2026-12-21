import Leaner.Source.Local.BooleanExpr
import Leaner.Source.Local.Conditional

-- ECMAScript module SHA-256: defcf9b7014a6c40cb9c664ba5dbd156947d3d72edd4d273d6ef61aa9d293f99
namespace Access

def «allowed» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "active" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "blocked" true (.lit (args[1]?.getD .undefined)))
    (.ret (.andThen (.read "active") (.negated (.read "blocked"))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem allowed_correct :
    BooleanExpr.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 108, 108, 111, 119, 101, 100, 40, 97, 99, 116, 105, 118, 101, 44, 32,
      98, 108, 111, 99, 107, 101, 100, 41, 32, 123, 10, 32, 32, 32, 32, 114,
      101, 116, 117, 114, 110, 32, 97, 99, 116, 105, 118, 101, 32, 38, 38, 32,
      33, 98, 108, 111, 99, 107, 101, 100, 59, 10, 125, 10] "allowed" (.two "active" "blocked") (.conj .first (.neg .second)) «allowed» :=
  BooleanExpr.certify (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem allowed_conditional_correct :
    Conditional.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 108, 108, 111, 119, 101, 100, 40, 97, 99, 116, 105, 118, 101, 44, 32,
      98, 108, 111, 99, 107, 101, 100, 41, 32, 123, 10, 32, 32, 32, 32, 114,
      101, 116, 117, 114, 110, 32, 97, 99, 116, 105, 118, 101, 32, 38, 38, 32,
      33, 98, 108, 111, 99, 107, 101, 100, 59, 10, 125, 10] "allowed" "active" (some "blocked") (.binary .andThen .first (.negated .second)) «allowed» :=
  Conditional.certify (by decide +kernel) rfl

end Access
