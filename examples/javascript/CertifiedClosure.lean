import Leaner.Source.Heap
import Leaner.Source.Heap.Certified

-- ECMAScript module SHA-256: 6e2d2424c7e21d021f69e51bba8aed84c57640ae467d2981d76cafe4ca4c26e2
namespace CertifiedClosure

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "twice" true,
    .init "twice",
    .closure 1,
    .write "twice",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "twice", form := .ordinary, arity := 1, selfName := none, source := some (0, 7, 103), body := #[
    .reserve "start" true,
    .param 0,
    .init "start",
    .reserve "n" true,
    .reserve "bump" false,
    .read "start",
    .init "n",
    .closure 2,
    .init "bump",
    .read "bump",
    .lit .undefined,
    .call 0,
    .pop,
    .read "bump",
    .lit .undefined,
    .call 0,
    .ret,
    .lit .undefined,
    .ret] }

private def ts_function2 : _root_.Leaner.Source.Heap.Function :=
  { name := "bump", form := .arrow, arity := 0, selfName := none, source := some (0, 67, 9), body := #[
    .read "n",
    .unary .numeric,
    .unary .inc,
    .dup 0,
    .write "n",
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1, ts_function2], exports := [("twice", "twice")], sources := #["export function twice(start) {\n    let n = start;\n    const bump = () => ++n;\n    bump();\n    return bump();\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «twice» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "twice" args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem twice_correct :
    _root_.Leaner.Source.Heap.Certified.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      116, 119, 105, 99, 101, 40, 115, 116, 97, 114, 116, 41, 32, 123, 10, 32,
      32, 32, 32, 108, 101, 116, 32, 110, 32, 61, 32, 115, 116, 97, 114, 116,
      59, 10, 32, 32, 32, 32, 99, 111, 110, 115, 116, 32, 98, 117, 109, 112,
      32, 61, 32, 40, 41, 32, 61, 62, 32, 43, 43, 110, 59, 10, 32, 32,
      32, 32, 98, 117, 109, 112, 40, 41, 59, 10, 32, 32, 32, 32, 114, 101,
      116, 117, 114, 110, 32, 98, 117, 109, 112, 40, 41, 59, 10, 125, 10] (.twice true) ts_program «twice» :=
  _root_.Leaner.Source.Heap.Certified.certify (by decide +kernel) rfl rfl (by
    intro x y
    heap_refl)

theorem twice_result (start : Int) :
    _root_.Leaner.Source.Heap.Returns («twice» [.bigint start]) (.prim (.bigint (start + 2))) :=
  twice_correct.returns start 0 rfl

end CertifiedClosure
