import Leaner.Source.Local.Certified

-- ECMAScript module SHA-256: c8f42f83ace9c6ba10ca6e367c7a1277dfa0b8da5f39f270354fd050c350ead7
namespace Negate

def «negate» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "value" true (.lit (args[0]?.getD .undefined)))
    (.ret (.negated (.read "value"))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem negate_correct :
    Certified.BooleanCorrect
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      110, 101, 103, 97, 116, 101, 40, 118, 97, 108, 117, 101, 41, 32, 123, 10,
      32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 33, 118, 97, 108, 117,
      101, 59, 10, 125, 10] "negate" «negate» :=
  Certified.boolean (parameter := "value") (by decide) rfl

end Negate
