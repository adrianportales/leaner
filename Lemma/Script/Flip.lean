import Lemma.Script.Run
import Lemma.Script.Proofs

namespace Lemma.Script

/-- The extended file runner retains the R1 guarantee for all arithmetic inputs. -/
theorem arithmetic_file {bytes : List UInt8} {p : Program} (h : parse bytes = .ok p) :
    runFileBytes bytes .console defaultFuel = .ok ⟨trace p, .normal⟩ := by
  have old := default_run h
  simp only [run, h, bind, Except.bind] at old
  simp only [parse, bind, Except.bind] at h
  unfold runFileBytes parseFile
  cases ht : tokenize bytes with
  | error => simp [ht] at h
  | ok ts =>
    simp only [ht] at h
    simp only [bind, Except.bind, h, pure, Except.pure]
    exact old

namespace Functions

def flipBytes (b : Bool) : List UInt8 :=
  let arg := if b then "true" else "false"
  ("function flip(x) { return !x; }\nconsole.log(flip(" ++ arg ++
    "));\nconsole.log(flip(flip(" ++ arg ++ ")));\n").toUTF8.data.toList

/- The first log observes one call. The second passes the result of
another call directly to flip. Both use the file parser and machine. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem flip_twice (b : Bool) :
    (runFileBytes (flipBytes b) .console defaultFuel).toOption =
      some ⟨[.boolean (!b), .boolean b], .normal⟩ := by
  cases b <;> decide +kernel

end Functions
end Lemma.Script
