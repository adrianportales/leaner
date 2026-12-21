import Leaner.Source.Local

-- ECMAScript module SHA-256: 9c1f1166c71b6384adb0f8356f9ace4b5905eb14950c7042cb1f97e7d3232fa9
namespace Positive

def «total» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "x" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "y" true (.lit (args[1]?.getD .undefined)))
    (.seq (.declare "z" true (.lit (args[2]?.getD .undefined)))
    (.seq (.declare "sum" true (.lit (.bigint 0)))
    (.seq (.block (.seq (.seq (.reserve "amount" false)
    (.seq (.declare "#0" true (.read "x"))
    (.declare "#1" true (.read "y"))))
    (.seq (.declare "#2" true (.read "z"))
    (.seq (.declare "#3" true (.lit (.number .zero)))
    (.forLoop (.bin .lt (.read "#3") (.lit (.bigint 3))) (.seq (.declare "amount" false (.choose (.bin .lt (.read "#3") (.lit (.bigint 1))) (.choose (.bin .eq (.read "#3") (.lit (.bigint 0))) (.read "#0") (.lit .undefined)) (.choose (.bin .lt (.read "#3") (.lit (.bigint 2))) (.choose (.bin .eq (.read "#3") (.lit (.bigint 1))) (.read "#1") (.lit .undefined)) (.choose (.bin .eq (.read "#3") (.lit (.bigint 2))) (.read "#2") (.lit .undefined))))) (.block (.branch (.bin .gt (.read "amount") (.lit (.bigint 0))) (.seq (.assign "sum" (.bin .add (.read "sum") (.read "amount")))
    (.evaluate (.read "sum"))) .skip))) (.assign "#3" (.unary .inc (.read "#3"))))))))
    (.ret (.read "sum")))))))

end Positive
