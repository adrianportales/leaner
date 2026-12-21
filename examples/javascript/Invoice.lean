import Leaner.Source.Local.Compose

-- ECMAScript module SHA-256: bea6a4941a8ea4256728bfbb9c65bf90313f797e5c4266747216422a24c7f11f
namespace Invoice

private def ts_moduleFunctions (entry : _root_.Leaner.Source.Local.Stmt) : _root_.Leaner.Source.Local.Stmt :=
  (.withFunction "product" ["count", "rate"] (.ret (.bin .mul (.read "count") (.read "rate")))
  entry)

def «invoice» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  ts_moduleFunctions (.seq (.declare "quantity" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "unitPrice" true (.lit (args[1]?.getD .undefined)))
    (.seq (.seq (.declare "#0" false (.read "quantity"))
    (.declare "#1" false (.bin .add (.read "unitPrice") (.lit (.bigint 1)))))
    (.seq (.declare "#2" true (.lit .undefined))
    (.seq (.call "#2" "product" [(.read "#0"), (.read "#1")])
    (.ret (.read "#2")))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem invoice_correct :
    Compose.Correct
      [102, 117, 110, 99, 116, 105, 111, 110, 32, 112, 114, 111, 100, 117, 99, 116,
      40, 99, 111, 117, 110, 116, 44, 32, 114, 97, 116, 101, 41, 32, 123, 10,
      32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 99, 111, 117, 110, 116,
      32, 42, 32, 114, 97, 116, 101, 59, 10, 125, 10, 10, 101, 120, 112, 111,
      114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32, 105, 110, 118, 111,
      105, 99, 101, 40, 113, 117, 97, 110, 116, 105, 116, 121, 44, 32, 117, 110,
      105, 116, 80, 114, 105, 99, 101, 41, 32, 123, 10, 32, 32, 32, 32, 114,
      101, 116, 117, 114, 110, 32, 112, 114, 111, 100, 117, 99, 116, 40, 113, 117,
      97, 110, 116, 105, 116, 121, 44, 32, 117, 110, 105, 116, 80, 114, 105, 99,
      101, 32, 43, 32, 49, 110, 41, 59, 10, 125, 10] "invoice" "quantity" "unitPrice" "product" "count" "rate" (.binary .mul .first .second) .first (.binary .add .second (.lit 1)) «invoice» :=
  Compose.certify (by decide) rfl

end Invoice
