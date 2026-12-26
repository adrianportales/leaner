import Lemma.Script.Objects
import Lemma.Source.Operators

namespace Lemma.Script.Functions
open Source

namespace Arrays

-- Each step runs on the script machine. Reads and writes may call user
-- functions, so presence checks happen as we visit each index.
inductive Op where
  | read (index : Nat) (includeHoles : Bool)
  | put (index : Nat)
  | store (index : Nat) (value : Datum)
  | remove (index : Nat)
  | copyOut (index : Nat)
  | resize (length : Nat)
  | finishCopy (length : Nat)
  | visit (index : Nat)
  | append (value : Datum)
  | finishConcat
  | flatten (source : Datum) (index limit depth : Nat)

structure Plan where
  source : Datum
  pending : List Op
  stack : List (Option Datum) := []
  result : Datum := .primitive .undefined
  outputLength : Option Nat := none
  callback : Option (String × Datum × Datum) := none
  selected : Nat := 0

def number (n : Nat) : Datum := .primitive (.number (.ofNat n))

private def numeric : Datum → Option JS.Number
  | .primitive (.number n) => some n
  | .primitive (.string units) => some (StringNumeric.toNumber units)
  | .primitive .null => some .zero
  | .primitive (.bool b) => some (.ofNat (if b then 1 else 0))
  | _ => none

def lengthOf (v : Datum) : Option Nat := do
  if v matches .primitive .undefined then return 0
  let n ← numeric v
  if !n.isFinite then return if n.isNaN || n.signBit then 0 else 9007199254740991
  return min n.truncInt.toNat 9007199254740991

private def relative (len fallback : Nat) (arg : Option Datum) : Option Nat := do
  match arg with
  | none | some (.primitive .undefined) => return fallback
  | some arg =>
    let n ← numeric arg
    if !n.isFinite then return if n.isNaN || n.signBit then 0 else len
    let i := n.truncInt
    return if i < 0 then (Int.ofNat len + i).toNat else min len i.toNat

private def move (src dst count : Nat) (backward : Bool) : List Op :=
  let order := List.range count
  let order := if backward then order.reverse else order
  order.flatMap fun i => [.read (src + i) false, .put (dst + i)]

private def stores (start : Nat) (args : List Datum) : List Op :=
  args.zipIdx.map fun (v, i) => .store (start + i) v

def copy (start count : Nat) (offset := 0) : List Op :=
  (List.range count).flatMap fun i => [.read (start + i) false, .copyOut (offset+i)]

-- Limit the expanded instruction list. Array lengths themselves remain sparse.
def scanLimit := 16384

def plan (method : String) (source : Datum) (len : Nat) (args : List Datum) : Option Plan := do
  let base : Plan := { source, pending := [] }
  if method == "push" then
    let n := len + args.length
    return { base with pending := stores len args ++ [.resize n], result := number n }
  if method == "pop" then
    let ops := if len == 0 then [] else [Op.read (len-1) true, .remove (len-1)]
    return { base with pending := ops ++ [.resize (len-1)] }
  guard (len ≤ scanLimit)
  match method with
  | "shift" =>
    let ops := if len == 0 then [] else Op.read 0 true :: move 1 0 (len-1) false ++ [.remove (len-1)]
    return { base with pending := ops ++ [.resize (len-1)] }
  | "unshift" =>
    let n := len + args.length
    let ops := if args.isEmpty then [] else move 0 args.length len true
    return { base with pending := ops ++ stores 0 args ++ [.resize n], result := number n }
  | "reverse" =>
    let ops := (List.range (len/2)).flatMap fun i =>
      let j := len-1-i
      [Op.read i false, .read j false, .put i, .put j]
    return { base with pending := ops, result := source }
  | "fill" =>
    let start ← relative len 0 args[1]?
    let stop ← relative len len args[2]?
    let v := args.head?.getD (.primitive .undefined)
    return { base with pending := (List.range (stop-start)).map (fun i => .store (start+i) v), result := source }
  | "copyWithin" =>
    let dst ← relative len 0 args[0]?
    let src ← relative len 0 args[1]?
    let stop ← relative len len args[2]?
    let count := min (len-dst) (stop-src)
    -- Only overlapping rightward copies run backwards. A getter can
    -- observe the difference even when both ranges have the same values.
    let backward := src < dst && dst < src + count
    return { base with pending := move src dst count backward, result := source }
  | "flat" =>
    let depth ← match args.head? with
      | none | some (.primitive .undefined) => pure 1
      | some v => lengthOf v
    return { base with pending := [.flatten source 0 len depth], outputLength := some 0 }
  | "map" | "flatMap" | "filter" | "forEach" =>
    let fn := args.head?.getD (.primitive .undefined)
    let receiver := args[1]?.getD (.primitive .undefined)
    let size := if method == "forEach" then none else some (if method == "map" then len else 0)
    return { base with pending := (List.range len).map Op.visit, outputLength := size, callback := some (method, fn, receiver) }
  | "slice" =>
    let start ← relative len 0 args[0]?
    let stop ← relative len len args[1]?
    return { base with pending := copy start (stop-start) ++ [.finishCopy (stop-start)], outputLength := some (stop-start) }
  | "splice" =>
    let start ← relative len 0 args[0]?
    let count ← match (args[1]? : Option Datum) with
      | none => pure (if args.isEmpty then 0 else len-start)
      | some (.primitive .undefined) => pure 0
      | some v => do
        let n ← numeric v
        pure (if n.isFinite then min (len-start) n.truncInt.toNat else if n.isNaN || n.signBit then 0 else len-start)
    let insert := args.drop 2
    let size := len-count+insert.length
    let moves := if count == insert.length then []
      else move (start+count) (start+insert.length) (len-start-count) (insert.length > count)
    let deletes := (List.range (len-size)).map fun i => Op.remove (len-1-i)
    let ops := copy start count ++ [.finishCopy count] ++ moves ++ deletes ++ stores start insert ++ [.resize size]
    return { base with pending := ops, outputLength := some count }
  | _ => failure

end Arrays
end Lemma.Script.Functions
