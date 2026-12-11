import Reference.SeenArgs

open Libp2p.SeenArgs

private def check (entries capacity : Nat) : IO Unit := do
  let index := entries + capacity * 96
  let d := describe entries capacity index
  unless d.indexOffset == index && d.slots == capacity + capacity &&
      d.entriesOffset == entries && d.stride == 96 do
    throw (IO.userError s!"seen-cache reference disagrees at offset {entries}, capacity {capacity}")

def main : IO Unit := do
  for capacity in [1, 2, 3, 127, 128, 255, 256, 257, 65535, 65536, 16777215, 16777216] do
    for entries in [2008, 2016, 4096, 65528, 65536, 4294967296] do
      check entries capacity
  IO.println "REFERENCE VECTORS PASS 72"
