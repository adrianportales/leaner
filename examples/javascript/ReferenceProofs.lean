import References
import Leaner.Source.Heap.Proof

/-!
Properties of three generated programs, quantified over all BigInt values.
The bound is a witness for the finite run. None of the statements has
a fuel hypothesis or assumes an initial value of a captured cell.
-/
open Leaner.Source
namespace ReferenceProofs

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem twice (n : Int) :
    Heap.Returns (References.twice [.bigint n]) (.prim (.bigint (n + 2))) := by
  rw [show n + 2 = n + 1 + 1 by omega]
  apply Heap.returns_of_observe (n := 250)
  heap_refl

theorem read_after_throw (n : Int) :
    Heap.Returns (References.readAfterThrow [.bigint n]) (.prim (.bigint (n + 1))) := by
  apply Heap.returns_of_observe (n := 250)
  heap_refl

theorem replace_return (n : Int) :
    Heap.Throws (References.replaceReturn [.bigint n]) (.prim (.bigint n)) := by
  apply Heap.throws_of_observe (n := 250) (name := none)
  heap_refl

theorem twice_no_throw (n : Int) (v : Heap.Val) :
    ¬ Heap.Throws (References.twice [.bigint n]) v :=
  Heap.returns_excludes_throw (twice n)

end ReferenceProofs
