import Leaner.Source.Local.Named
import Leaner.Source.Local.Arithmetic

-- ECMAScript module SHA-256: 6c455f7a47cb686738b332436275f759d96ddec94ba34f03d007bae17a53d5de
namespace Product

def «product» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "count" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "rate" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .mul (.read "count") (.read "rate")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem product_correct :
    Named.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      112, 114, 111, 100, 117, 99, 116, 40, 99, 111, 117, 110, 116, 44, 32, 114,
      97, 116, 101, 41, 32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114,
      110, 32, 99, 111, 117, 110, 116, 32, 42, 32, 114, 97, 116, 101, 59, 10,
      125, 10] "product" "count" "rate" (.binary .mul .first .second) «product» :=
  Named.certify (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem product_arithmetic_correct :
    Arithmetic.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      112, 114, 111, 100, 117, 99, 116, 40, 99, 111, 117, 110, 116, 44, 32, 114,
      97, 116, 101, 41, 32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114,
      110, 32, 99, 111, 117, 110, 116, 32, 42, 32, 114, 97, 116, 101, 59, 10,
      125, 10] "product" "count" (some "rate") (.binary .mul .first .second) «product» :=
  Arithmetic.certify (by decide +kernel) rfl

end Product
