import Leaner.Script.Proofs

open Leaner.Script

theorem HelloProof.result :
    Executes [99, 111, 110, 115, 111, 108, 101, 46, 108, 111, 103, 40, 49, 32, 43, 32, 50, 32, 42, 32, 51, 41, 59, 10] .console [.log (.ofNat 7)] :=
  run_sound (fuel := defaultFuel) (by decide +kernel)
