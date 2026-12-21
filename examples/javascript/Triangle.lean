import Leaner.Source.Local.While

-- ECMAScript module SHA-256: e96c5af21d8c580ee15fd1a31af0fdbaf9651e289ec7ff07015e6f9d073b34d7
namespace Triangle

def «triangle» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "count" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "total" true (.lit (.bigint 0)))
    (.seq (.whileDo (.bin .gt (.read "count") (.lit (.bigint 0))) (.seq (.seq (.assign "total" (.bin .add (.read "total") (.read "count")))
    (.evaluate (.read "total")))
    (.seq (.assign "count" (.unary .dec (.read "count")))
    (.evaluate (.read "count")))))
    (.ret (.read "total")))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem triangle_correct :
    While.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      116, 114, 105, 97, 110, 103, 108, 101, 40, 99, 111, 117, 110, 116, 41, 32,
      123, 10, 32, 32, 32, 32, 108, 101, 116, 32, 116, 111, 116, 97, 108, 32,
      61, 32, 48, 110, 59, 10, 32, 32, 32, 32, 119, 104, 105, 108, 101, 32,
      40, 99, 111, 117, 110, 116, 32, 62, 32, 48, 110, 41, 32, 123, 10, 32,
      32, 32, 32, 32, 32, 32, 32, 116, 111, 116, 97, 108, 32, 43, 61, 32,
      99, 111, 117, 110, 116, 59, 10, 32, 32, 32, 32, 32, 32, 32, 32, 45,
      45, 99, 111, 117, 110, 116, 59, 10, 32, 32, 32, 32, 125, 10, 32, 32,
      32, 32, 114, 101, 116, 117, 114, 110, 32, 116, 111, 116, 97, 108, 59, 10,
      125, 10] "triangle" "count" "total" 0 .add .predec «triangle» :=
  While.certify (by decide +kernel) rfl

end Triangle
