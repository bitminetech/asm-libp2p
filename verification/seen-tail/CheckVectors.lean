import Reference.SeenTail

open Libp2p.SeenTail

def cases : List (Nat × Nat × Nat × Nat × Nat) :=
  (List.range 16).flatMap fun index =>
    let count := index + 1
    (List.range count).flatMap fun head =>
      (List.range (count + 1)).map fun used =>
        let start := 2008 + 8 * (head % 5)
        let expected := if used = 0 then 0 else start + 96 *
          (if used ≤ head then head - used else count - (used - head))
        (start, count, head, used, expected)

def boundaries : List (Nat × Nat × Nat × Nat × Nat) :=
  let max := Libp2p.SeenArgs.maxCapacity
  [(2048, max, 0, 0, 0), (2048, max, 0, 1, 2048 + 96 * (max - 1)),
   (2048, max, max - 1, 1, 2048 + 96 * (max - 2)),
   (2048, max, 0, max, 2048), (2048, max, max - 1, max, 2048 + 96 * (max - 1)),
   (2048, max, max - 1, 0, 0), (2048, max, max - 1, max - 1, 2048),
   (0xffffffff00000000, max, max - 1, max, 0xffffffff5fffffa0)]

def main : IO Unit := do
  let vectors := cases ++ boundaries
  for (entries, count, head, used, expected) in vectors do
    let present := offset entries count head used
    let machine := scalarOffset (BitVec.ofNat 64 entries) (BitVec.ofNat 64 count)
      (BitVec.ofNat 64 head) (BitVec.ofNat 64 used)
    if present != expected || machine.toNat != expected then
      throw (IO.userError s!"SeenTail reference mismatch at {entries}, {count}, {head}, {used}")
  IO.println s!"SeenTail reference vectors: {vectors.length} cases passed"
