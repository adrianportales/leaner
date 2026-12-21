import Leaner.Source.Heap
import Leaner.Source.Heap.Certified

-- ECMAScript module SHA-256: 8062fcea2acc03240209def002d21c79f6aa9b49d4972bb2fad1767f0b7adb1b
namespace CertifiedDivision

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "compute" true,
    .init "compute",
    .closure 1,
    .write "compute",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "compute", form := .ordinary, arity := 2, selfName := none, source := some (0, 7, 44), body := #[
    .reserve "a" true,
    .reserve "b" true,
    .param 0,
    .init "a",
    .param 1,
    .init "b",
    .read "a",
    .read "b",
    .binary .div,
    .ret,
    .lit .undefined,
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1], exports := [("compute", "compute")], sources := #["export function compute(a, b) {\n    return a / b;\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «compute» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "compute" args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem compute_correct :
    _root_.Leaner.Source.Heap.Certified.ArithmeticCorrect
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      99, 111, 109, 112, 117, 116, 101, 40, 97, 44, 32, 98, 41, 32, 123, 10,
      32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 97, 32, 47, 32, 98,
      59, 10, 125, 10] .div ts_program «compute» :=
  _root_.Leaner.Source.Heap.Certified.arithmetic (by decide +kernel) rfl rfl (by
    intro x y
    cases y with
    | ofNat n => cases n <;> heap_refl
    | negSucc n => heap_refl)

theorem compute_result (a b : Int) (nonzero : b ≠ 0) :
    _root_.Leaner.Source.Heap.Returns («compute» [.bigint a, .bigint b]) (.prim (.bigint (a.tdiv b))) :=
  compute_correct.returns a b (if_neg nonzero)

theorem compute_zero (a : Int) :
    _root_.Leaner.Source.Heap.Certified.ThrowsRangeError («compute» [.bigint a, .bigint 0]) :=
  compute_correct.rangeError a 0 rfl

end CertifiedDivision
