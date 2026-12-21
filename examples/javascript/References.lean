import Leaner.Source.Heap

-- ECMAScript module SHA-256: 608966783312262f15a8a809bb0d1445fe86f195f6b59dc640b19331f02a0434
namespace References

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "twice" true,
    .init "twice",
    .lit .undefined,
    .reserve "readAfterThrow" true,
    .init "readAfterThrow",
    .lit .undefined,
    .reserve "replaceReturn" true,
    .init "replaceReturn",
    .closure 1,
    .write "replaceReturn",
    .closure 2,
    .write "readAfterThrow",
    .closure 3,
    .write "twice",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "replaceReturn", form := .ordinary, arity := 1, selfName := none, source := some (0, 316, 105), body := #[
    .reserve "start" true,
    .param 0,
    .init "start",
    .finallyAt 9,
    .enter,
    .lit (.bigint 4),
    .ret,
    .leave,
    .escape 14 1,
    .enter,
    .read "start",
    .raise,
    .leave,
    .resume,
    .lit .undefined,
    .ret] }

private def ts_function2 : _root_.Leaner.Source.Heap.Function :=
  { name := "readAfterThrow", form := .ordinary, arity := 1, selfName := none, source := some (0, 119, 188), body := #[
    .reserve "start" true,
    .param 0,
    .init "start",
    .reserve "box" false,
    .reserve "alias" false,
    .object,
    .lit (.string [118, 97, 108, 117, 101]),
    .read "start",
    .define .data true,
    .init "box",
    .read "box",
    .init "alias",
    .catchAt 23,
    .enter,
    .read "alias",
    .lit (.string [118, 97, 108, 117, 101]),
    .update true false,
    .pop,
    .lit (.bigint 0),
    .raise,
    .leave,
    .leave,
    .jump 32,
    .enter,
    .pop,
    .enter,
    .read "box",
    .lit (.string [118, 97, 108, 117, 101]),
    .get,
    .ret,
    .leave,
    .leave,
    .lit .undefined,
    .ret] }

private def ts_function3 : _root_.Leaner.Source.Heap.Function :=
  { name := "twice", form := .ordinary, arity := 1, selfName := none, source := some (0, 7, 103), body := #[
    .reserve "start" true,
    .param 0,
    .init "start",
    .reserve "n" true,
    .reserve "bump" false,
    .read "start",
    .init "n",
    .closure 4,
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

private def ts_function4 : _root_.Leaner.Source.Heap.Function :=
  { name := "bump", form := .arrow, arity := 0, selfName := none, source := some (0, 67, 9), body := #[
    .read "n",
    .unary .numeric,
    .unary .inc,
    .dup 0,
    .write "n",
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1, ts_function2, ts_function3, ts_function4], exports := [("twice", "twice"), ("readAfterThrow", "readAfterThrow"), ("replaceReturn", "replaceReturn")], sources := #["export function twice(start) {\n    let n = start;\n    const bump = () => ++n;\n    bump();\n    return bump();\n}\n\nexport function readAfterThrow(start) {\n    const box = { value: start };\n    const alias = box;\n    try {\n        alias.value++;\n        throw 0n;\n    } catch {\n        return box.value;\n    }\n}\n\nexport function replaceReturn(start) {\n    try {\n        return 4n;\n    } finally {\n        throw start;\n    }\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «twice» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "twice" args

def «readAfterThrow» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "readAfterThrow" args

def «replaceReturn» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "replaceReturn" args

end References
