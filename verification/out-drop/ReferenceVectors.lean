import Reference.OutDrop

open Libp2p.OutDrop

private def check (length count pattern : Nat) : IO Unit := do
  let valid := length ≤ capacity && count ≤ length
  let size := if valid then length - count else length
  let before : Bytes := fun i => UInt8.ofNat ((i * 71) ^^^ (i / 16 + length * 11 + pattern))
  unless status length count == (if valid then 0 else 1) && remaining length count == size do
    throw (IO.userError s!"bad result at length {length}, count {count}")
  for i in [0, size / 2, size - 1, size, capacity - 1] do
    let source := if valid && i < size then count + i else i
    unless payload before length count i == before source do
      throw (IO.userError s!"bad byte {i} at length {length}, count {count}")

def main : IO Unit := do
  let mut tests := 0
  for length in [:capacity+1] do
    for count in [:length+2] do
      check length count (length + count)
      tests := tests + 1
    check length (2^64 - 1) 1
    tests := tests + 1
  let invalid := [capacity+1, capacity+8, 2^64 - 1]
  for length in invalid do
    for count in 0 :: invalid do
      check length count 0
      tests := tests + 1
  IO.println s!"REFERENCE PASS {tests} output prefix removal cases"
