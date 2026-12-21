import Leaner.Source.Local.Certified

-- ECMAScript module SHA-256: 8dd2ee2a3d8e2549cde46d6944d0c97f48f664414c60dc9ca4f3d89e083d3772
namespace Grant

def «grant» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "available" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "requested" true (.lit (args[1]?.getD .undefined)))
    (.seq (.branch (.orElse (.bin .le (.read "available") (.lit (.bigint 0))) (.bin .le (.read "requested") (.lit (.bigint 0)))) (.ret (.lit (.bigint 0))) .skip)
    (.ret (.choose (.bin .le (.read "requested") (.read "available")) (.read "requested") (.read "available"))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem grant_correct :
    Certified.BigIntCorrect
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      103, 114, 97, 110, 116, 40, 97, 118, 97, 105, 108, 97, 98, 108, 101, 44,
      32, 114, 101, 113, 117, 101, 115, 116, 101, 100, 41, 32, 123, 10, 32, 32,
      32, 32, 105, 102, 32, 40, 97, 118, 97, 105, 108, 97, 98, 108, 101, 32,
      60, 61, 32, 48, 110, 32, 124, 124, 32, 114, 101, 113, 117, 101, 115, 116,
      101, 100, 32, 60, 61, 32, 48, 110, 41, 10, 32, 32, 32, 32, 32, 32,
      32, 32, 114, 101, 116, 117, 114, 110, 32, 48, 110, 59, 10, 32, 32, 32,
      32, 114, 101, 116, 117, 114, 110, 32, 114, 101, 113, 117, 101, 115, 116, 101,
      100, 32, 60, 61, 32, 97, 118, 97, 105, 108, 97, 98, 108, 101, 32, 63,
      32, 114, 101, 113, 117, 101, 115, 116, 101, 100, 32, 58, 32, 97, 118, 97,
      105, 108, 97, 98, 108, 101, 59, 10, 125, 10] "grant" «grant» :=
  Certified.bigint (form := .grant) (by decide) rfl rfl

end Grant
