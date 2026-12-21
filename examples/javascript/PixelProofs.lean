import CertifiedPixel

/-! A client of the compiler-generated certificate. The result and byte
bounds hold for every in-bounds coordinate, including dimensions larger
than a JavaScript Number can represent exactly. -/
namespace PixelProofs
open Leaner.Source CertifiedPixel

theorem inBounds (row col width height : Int)
    (hr : 0 ≤ row) (hr' : row < height) (hc : 0 ≤ col) (hc' : col < width) :
    ∃ offset : Int,
      Heap.Returns (pixelOffset [.bigint row, .bigint col, .bigint width]) (.prim (.bigint offset)) ∧
      4 ∣ offset ∧ 0 ≤ offset ∧ offset + 4 ≤ 4 * (height * width) := by
  refine ⟨4 * (row * width + col), pixelOffset_result row col width, ⟨row * width + col, rfl⟩, ?_, ?_⟩
  · have := Int.mul_nonneg hr (show 0 ≤ width by omega)
    omega
  · have h := Int.mul_le_mul_of_nonneg_right (show row + 1 ≤ height by omega)
      (show 0 ≤ width by omega)
    rw [Int.add_mul, Int.one_mul] at h
    omega

end PixelProofs
