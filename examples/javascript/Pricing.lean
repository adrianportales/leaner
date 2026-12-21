import Leaner.Source.Local.Infix
import Leaner.Source.Local.Arithmetic

-- ECMAScript module SHA-256: e563d704ec00c2b990ec175e5f3168a3a4b8be5946e047dcb21b231d03a8a5d8
namespace Pricing

def «total» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "a" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "b" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .add (.read "a") (.bin .mul (.read "b") (.lit (.bigint 2)))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem total_correct :
    Infix.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      116, 111, 116, 97, 108, 40, 97, 44, 32, 98, 41, 32, 123, 10, 32, 32,
      32, 32, 114, 101, 116, 117, 114, 110, 32, 97, 32, 43, 32, 98, 32, 42,
      32, 50, 110, 59, 10, 125, 10] "total" (.binary .add .first (.binary .mul .second (.lit 2))) «total» :=
  Infix.certify (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem total_arithmetic_correct :
    Arithmetic.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      116, 111, 116, 97, 108, 40, 97, 44, 32, 98, 41, 32, 123, 10, 32, 32,
      32, 32, 114, 101, 116, 117, 114, 110, 32, 97, 32, 43, 32, 98, 32, 42,
      32, 50, 110, 59, 10, 125, 10] "total" "a" (some "b") (.binary .add .first (.binary .mul .second (.bigint 2))) «total» :=
  Arithmetic.certify (by decide +kernel) rfl

end Pricing
