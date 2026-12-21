import Leaner.Source.Local

-- ECMAScript module SHA-256: 82a3101bcd1bced0d129eea964e209fbd8cc04d6ee0aea9267b795ced7cab12e
namespace Factorial

private def ts_moduleFunctions (entry : _root_.Leaner.Source.Local.Stmt) : _root_.Leaner.Source.Local.Stmt :=
  (.withFunction "fact" ["n"] (.branch (.read "n") (.seq (.seq (.declare "#2" false (.read "n"))
    (.declare "#0" false (.bin .sub (.read "n") (.lit (.bigint 1)))))
    (.seq (.declare "#1" true (.lit .undefined))
    (.seq (.call "#1" "fact" [(.read "#0")])
    (.ret (.bin .mul (.read "#2") (.read "#1")))))) (.ret (.lit (.bigint 1))))
  entry)

def «fact» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  ts_moduleFunctions (.seq (.declare "n" true (.lit (args[0]?.getD .undefined)))
    (.branch (.read "n") (.seq (.seq (.declare "#2" false (.read "n"))
    (.declare "#0" false (.bin .sub (.read "n") (.lit (.bigint 1)))))
    (.seq (.declare "#1" true (.lit .undefined))
    (.seq (.call "#1" "fact" [(.read "#0")])
    (.ret (.bin .mul (.read "#2") (.read "#1")))))) (.ret (.lit (.bigint 1)))))

end Factorial
