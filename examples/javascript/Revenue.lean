import Leaner.Source.Local.Binding

-- ECMAScript module SHA-256: a98d9a2ea9641996608305df49e2891437b3de44a55bb76cef0608666f2af0e2
namespace Revenue

def «revenue» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "price" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "count" true (.lit (args[1]?.getD .undefined)))
    (.seq (.declare "total" false (.bin .mul (.read "price") (.read "count")))
    (.ret (.bin .sub (.read "total") (.lit (.bigint 1)))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem revenue_correct :
    Binding.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      114, 101, 118, 101, 110, 117, 101, 40, 112, 114, 105, 99, 101, 44, 32, 99,
      111, 117, 110, 116, 41, 32, 123, 10, 32, 32, 32, 32, 99, 111, 110, 115,
      116, 32, 116, 111, 116, 97, 108, 32, 61, 32, 112, 114, 105, 99, 101, 32,
      42, 32, 99, 111, 117, 110, 116, 59, 10, 32, 32, 32, 32, 114, 101, 116,
      117, 114, 110, 32, 116, 111, 116, 97, 108, 32, 45, 32, 49, 110, 59, 10,
      125, 10] "revenue" "price" "count" "total" (.binary .mul .first .second) (.binary .sub .bound (.lit 1)) «revenue» :=
  Binding.certify (by decide) rfl

end Revenue
