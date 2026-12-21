import Leaner.Source.Local.Named
import Leaner.Source.Local.Arithmetic

-- ECMAScript module SHA-256: 671ca495bb50113814bc573f100c8eaf7be1d8a3179ac05cdc4c078a5d7ff534
namespace Addition

def «add» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "left" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "right" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .add (.read "left") (.read "right")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem add_correct :
    Named.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 100, 100, 40, 108, 101, 102, 116, 44, 32, 114, 105, 103, 104, 116, 41,
      32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 108, 101,
      102, 116, 32, 43, 32, 114, 105, 103, 104, 116, 59, 10, 125, 10] "add" "left" "right" (.binary .add .first .second) «add» :=
  Named.certify (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem add_arithmetic_correct :
    Arithmetic.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 100, 100, 40, 108, 101, 102, 116, 44, 32, 114, 105, 103, 104, 116, 41,
      32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 108, 101,
      102, 116, 32, 43, 32, 114, 105, 103, 104, 116, 59, 10, 125, 10] "add" "left" (some "right") (.binary .add .first .second) «add» :=
  Arithmetic.certify (by decide +kernel) rfl

end Addition
