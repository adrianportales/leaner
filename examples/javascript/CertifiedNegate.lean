import Leaner.Source.Heap
import Leaner.Source.Heap.Certified

-- ECMAScript module SHA-256: c8f42f83ace9c6ba10ca6e367c7a1277dfa0b8da5f39f270354fd050c350ead7
namespace CertifiedNegate

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "negate" true,
    .init "negate",
    .closure 1,
    .write "negate",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "negate", form := .ordinary, arity := 1, selfName := none, source := some (0, 7, 45), body := #[
    .reserve "value" true,
    .param 0,
    .init "value",
    .read "value",
    .logicalNot,
    .ret,
    .lit .undefined,
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1], exports := [("negate", "negate")], sources := #["export function negate(value) {\n    return !value;\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «negate» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "negate" args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem negate_correct :
    _root_.Leaner.Source.Heap.Certified.BooleanCorrect
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      110, 101, 103, 97, 116, 101, 40, 118, 97, 108, 117, 101, 41, 32, 123, 10,
      32, 32, 32, 32, 114, 101, 116, 117, 114, 110, 32, 33, 118, 97, 108, 117,
      101, 59, 10, 125, 10] "negate" "value" ts_program «negate» :=
  _root_.Leaner.Source.Heap.Certified.boolean (by decide +kernel) rfl rfl (by
    intro b
    heap_refl)

theorem negate_result (b : Bool) :
    _root_.Leaner.Source.Heap.Returns («negate» [.bool b]) (.bool (!b)) :=
  (negate_correct.target b).returns

end CertifiedNegate
