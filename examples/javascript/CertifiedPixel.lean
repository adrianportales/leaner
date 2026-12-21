import Leaner.Source.Heap
import Leaner.Source.Heap.Certified

-- ECMAScript module SHA-256: 5020efc754bdbc35c90a92daf076ab77c9b1627abc93040abe26e72ae72224d3
namespace CertifiedPixel

private def ts_function0 : _root_.Leaner.Source.Heap.Function :=
  { name := "", form := .module, arity := 0, selfName := none, body := #[
    .lit .undefined,
    .reserve "pixelOffset" true,
    .init "pixelOffset",
    .closure 1,
    .write "pixelOffset",
    .moduleEnd] }

private def ts_function1 : _root_.Leaner.Source.Heap.Function :=
  { name := "pixelOffset", form := .ordinary, arity := 3, selfName := none, source := some (0, 53, 107), body := #[
    .reserve "row" true,
    .reserve "column" true,
    .reserve "width" true,
    .param 0,
    .init "row",
    .param 1,
    .init "column",
    .param 2,
    .init "width",
    .reserve "pixel" false,
    .read "row",
    .read "width",
    .binary .mul,
    .read "column",
    .binary .add,
    .init "pixel",
    .lit (.bigint 4),
    .read "pixel",
    .binary .mul,
    .ret,
    .lit .undefined,
    .ret] }

def ts_program : _root_.Leaner.Source.Heap.Program :=
  { code := #[ts_function0, ts_function1], exports := [("pixelOffset", "pixelOffset")], sources := #["// Four bytes per pixel in a row-major image.\nexport function pixelOffset(row, column, width) {\n    const pixel = row * width + column;\n    return 4n * pixel;\n}\n"] }

def ts_init : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.instantiate ts_program

def «pixelOffset» (args : List _root_.Leaner.Source.Value) : _root_.Leaner.Source.Heap.State :=
  _root_.Leaner.Source.Heap.entry ts_program "pixelOffset" args

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pixelOffset_correct :
    _root_.Leaner.Source.Heap.Certified.Arithmetic.Correct
      [47, 47, 32, 70, 111, 117, 114, 32, 98, 121, 116, 101, 115, 32, 112, 101,
      114, 32, 112, 105, 120, 101, 108, 32, 105, 110, 32, 97, 32, 114, 111, 119,
      45, 109, 97, 106, 111, 114, 32, 105, 109, 97, 103, 101, 46, 10, 101, 120,
      112, 111, 114, 116, 32, 102, 117, 110, 99, 116, 105, 111, 110, 32, 112, 105,
      120, 101, 108, 79, 102, 102, 115, 101, 116, 40, 114, 111, 119, 44, 32, 99,
      111, 108, 117, 109, 110, 44, 32, 119, 105, 100, 116, 104, 41, 32, 123, 10,
      32, 32, 32, 32, 99, 111, 110, 115, 116, 32, 112, 105, 120, 101, 108, 32,
      61, 32, 114, 111, 119, 32, 42, 32, 119, 105, 100, 116, 104, 32, 43, 32,
      99, 111, 108, 117, 109, 110, 59, 10, 32, 32, 32, 32, 114, 101, 116, 117,
      114, 110, 32, 52, 110, 32, 42, 32, 112, 105, 120, 101, 108, 59, 10, 125,
      10] ⟨"pixelOffset", ["row", "column", "width"], [⟨"pixel", false, (.binary .add (.binary .mul (.ref "row") (.ref "width")) (.ref "column"))⟩], .normal,
        (.binary .mul (.literal 4) (.ref "pixel")), 53, 107⟩ ts_program «pixelOffset» :=
  _root_.Leaner.Source.Heap.Certified.Arithmetic.certify (fuel := 512) (by heap_refl) (by heap_refl) rfl (by
    intro input
    heap_refl)

theorem pixelOffset_result (ts_v0 ts_v1 ts_v2 : Int) :
    _root_.Leaner.Source.Heap.Returns («pixelOffset» [.bigint ts_v0, .bigint ts_v1, .bigint ts_v2]) (.prim (.bigint (
        let ts_v3 : Int := ((ts_v0 * ts_v2) + ts_v1)
        (4 * ts_v3)))) :=
  pixelOffset_correct.returns [ts_v0, ts_v1, ts_v2] rfl (by heap_refl)

end CertifiedPixel
