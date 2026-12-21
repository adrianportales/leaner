import Leaner.Source.Local.Unary

-- ECMAScript module SHA-256: 27f681e91b9638bfe3c38bb230036c4c5293d33a5c34871d02868cec74f21134
namespace SafeInteger

def «safeInteger» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "value" true (.lit (args[0]?.getD .undefined)))
    (.ret (.unary .isSafeInteger (.read "value"))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem safeInteger_correct :
    Unary.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      115, 97, 102, 101, 73, 110, 116, 101, 103, 101, 114, 40, 118, 97, 108, 117,
      101, 41, 32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32,
      78, 117, 109, 98, 101, 114, 46, 105, 115, 83, 97, 102, 101, 73, 110, 116,
      101, 103, 101, 114, 40, 118, 97, 108, 117, 101, 41, 59, 10, 125, 10] "safeInteger" "value" .isSafeInteger «safeInteger» :=
  Unary.certify (by decide) rfl

end SafeInteger
