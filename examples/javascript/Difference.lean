import Leaner.Source.Local.Arithmetic

-- ECMAScript module SHA-256: 03d67b118a009de7744b962a634f0e0729046afdde5b4fa8745114649c97907e
namespace Difference

def «difference» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "x" true (.lit (args[0]?.getD .undefined)))
    (.ret (.bin .sub (.bin .add (.read "x") (.lit (.number (.ofBits 0x4000000000000000)))) (.read "x"))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem difference_correct :
    Arithmetic.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      100, 105, 102, 102, 101, 114, 101, 110, 99, 101, 40, 120, 41, 32, 123, 10,
      32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 40, 120, 32, 43, 32,
      50, 41, 32, 45, 32, 120, 59, 10, 125, 10] "difference" "x" none (.binary .sub (.binary .add .first (.number 0x4000000000000000)) .first) «difference» :=
  Arithmetic.certify (by decide +kernel) rfl

end Difference
