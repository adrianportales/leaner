import Leaner.Source.Local.Equality

-- ECMAScript module SHA-256: bfba23f7a8223b24509842f7631469d31b89c02ff781fb91317746cff8a520cd
namespace Same

def «same» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "left" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "right" true (.lit (args[1]?.getD .undefined)))
    (.seq (.declare "#0" false (.read "left"))
    (.seq (.declare "#1" false (.read "right"))
    (.ret (.sameValue (.read "#0") (.read "#1")))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem same_correct :
    Equality.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      115, 97, 109, 101, 40, 108, 101, 102, 116, 44, 32, 114, 105, 103, 104, 116,
      41, 32, 123, 10, 32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 79,
      98, 106, 101, 99, 116, 46, 105, 115, 40, 108, 101, 102, 116, 44, 32, 114,
      105, 103, 104, 116, 41, 59, 10, 125, 10] "same" "left" "right" .sameValue «same» :=
  Equality.certify (by decide) rfl

end Same
