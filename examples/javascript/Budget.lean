import Leaner.Source.Local.Named
import Leaner.Source.Local.Conditional

-- ECMAScript module SHA-256: f7a2cbd4609dcbe4e2ec54b18f3226497f060336d5bc5143044cf480bd22d76a
namespace Budget

def «affordable» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Local.Stmt :=
  (.seq (.declare "balance" true (.lit (args[0]?.getD .undefined)))
    (.seq (.declare "cost" true (.lit (args[1]?.getD .undefined)))
    (.ret (.bin .ge (.read "balance") (.bin .mul (.read "cost") (.lit (.bigint 2)))))))

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem affordable_correct :
    Named.PredicateCorrect
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 102, 102, 111, 114, 100, 97, 98, 108, 101, 40, 98, 97, 108, 97, 110,
      99, 101, 44, 32, 99, 111, 115, 116, 41, 32, 123, 10, 32, 32, 32, 32,
      114, 101, 116, 117, 114, 110, 32, 98, 97, 108, 97, 110, 99, 101, 32, 62,
      61, 32, 99, 111, 115, 116, 32, 42, 32, 50, 110, 59, 10, 125, 10] "affordable" "balance" "cost" (.compare .ge .first (.binary .mul .second (.lit 2))) «affordable» :=
  Named.certifyPredicate (by decide) rfl

open Leaner.Source Leaner.Source.Local in
set_option maxRecDepth 4096 in
theorem affordable_conditional_correct :
    Conditional.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      97, 102, 102, 111, 114, 100, 97, 98, 108, 101, 40, 98, 97, 108, 97, 110,
      99, 101, 44, 32, 99, 111, 115, 116, 41, 32, 123, 10, 32, 32, 32, 32,
      114, 101, 116, 117, 114, 110, 32, 98, 97, 108, 97, 110, 99, 101, 32, 62,
      61, 32, 99, 111, 115, 116, 32, 42, 32, 50, 110, 59, 10, 125, 10] "affordable" "balance" (some "cost") (.binary .ge .first (.binary .mul .second (.bigint 2))) «affordable» :=
  Conditional.certify (by decide +kernel) rfl

end Budget
