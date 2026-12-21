import Leaner.Source.Heap
import Leaner.Source.Heap.Certified

-- ECMAScript module SHA-256: cef87ee32e0f5d0da5416d79d01368200ed4460270f32faddde740ba0aba8397
namespace CertifiedUpdate

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "update" true,
    .init "update",
    .closure 1,
    .write "update",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "update", form := .ordinary, arity := 2, selfName := none, source := some (0, 7, 138), body := #[
    .reserve "start" true,
    .reserve "delta" true,
    .param 0,
    .init "start",
    .param 1,
    .init "delta",
    .reserve "box" false,
    .reserve "alias" false,
    .object,
    .lit (.string [118, 97, 108, 117, 101]),
    .read "start",
    .define .data true,
    .init "box",
    .read "box",
    .init "alias",
    .read "alias",
    .lit (.string [118, 97, 108, 117, 101]),
    .getKeep,
    .read "delta",
    .binary .add,
    .put,
    .pop,
    .read "box",
    .lit (.string [118, 97, 108, 117, 101]),
    .get,
    .ret,
    .lit .undefined,
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1], exports := [("update", "update")], sources := #["export function update(start, delta) {\n    const box = { value: start };\n    const alias = box;\n    alias.value += delta;\n    return box.value;\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «update» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "update" args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem update_correct :
    _root_.Leaner.Source.Heap.Certified.Correct
      [101, 120, 112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32,
      117, 112, 100, 97, 116, 101, 40, 115, 116, 97, 114, 116, 44, 32, 100, 101,
      108, 116, 97, 41, 32, 123, 10, 32, 32, 32, 32, 99, 111, 110, 115, 116,
      32, 98, 111, 120, 32, 61, 32, 123, 32, 118, 97, 108, 117, 101, 58, 32,
      115, 116, 97, 114, 116, 32, 125, 59, 10, 32, 32, 32, 32, 99, 111, 110,
      115, 116, 32, 97, 108, 105, 97, 115, 32, 61, 32, 98, 111, 120, 59, 10,
      32, 32, 32, 32, 97, 108, 105, 97, 115, 46, 118, 97, 108, 117, 101, 32,
      43, 61, 32, 100, 101, 108, 116, 97, 59, 10, 32, 32, 32, 32, 114, 101,
      116, 117, 114, 110, 32, 98, 111, 120, 46, 118, 97, 108, 117, 101, 59, 10,
      125, 10] (.update .add .delta .normal) ts_program «update» :=
  _root_.Leaner.Source.Heap.Certified.certify (by decide +kernel) rfl rfl (by
    intro x y
    heap_refl)

theorem update_result (start delta : Int) :
    _root_.Leaner.Source.Heap.Returns («update» [.bigint start, .bigint delta]) (.prim (.bigint (start + delta))) :=
  update_correct.returns start delta rfl

end CertifiedUpdate
