import Leaner.Source.Local.Formula

-- ECMAScript module SHA-256: 50917ac44c66b7dc7c10d6a89e424dc1294e05ffd685f8eddf2bc7ea0495f7eb
namespace FormulaExample

def «compute42» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "a" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "b" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .div (.bin .add (.read "a") (.bin .mul (.read "b") (.lit (.bigint 2)))) (.bin .sub (.read "b") (.lit (.bigint 1)))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem compute42_correct :
    Formula.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      99, 111, 109, 112, 117, 116, 101, 52, 50, 40, 97, 44, 32, 98, 41, 32,
      123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 40, 40, 97,
      32, 43, 32, 40, 98, 32, 42, 32, 50, 110, 41, 41, 32, 47, 32, 40,
      98, 32, 45, 32, 49, 110, 41, 41, 59, 10, 125, 10] "compute42" (.binary .div (.binary .add .first (.binary .mul .second (.lit 2))) (.binary .sub .second (.lit 1))) «compute42» :=
  Formula.certify (by decide) rfl

end FormulaExample
