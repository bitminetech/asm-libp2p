import Reference.QEvDrop

open Libp2p.QEvDrop

private def check (serial size count : Nat) (mixed : Bool) : IO Unit := do
  let sizes := (List.range size).map fun i =>
    if mixed && (i + serial) % 4 == 0 then 24 else 32
  let records := sizes.map fun n => List.replicate n (0 : UInt8)
  let used := sizes.sum
  let skipped := (sizes.take count).sum
  let retained := used - skipped
  let before : Libp2p.Copy.Memory := fun i => UInt8.ofNat (29 * i + 37 * serial + i / 64)
  let after := resultMemory before 0 records count
  unless used ≤ capacity && status == 0 && removed records count == skipped &&
      byteCount (remaining records count) == retained do
    throw (IO.userError s!"wrong record count in case {serial}")
  for i in [0, 8, 15, 16, 17, 18, 23, 24, 24 + retained / 2, 23 + retained,
      24 + retained, 23 + used, 23 + capacity, 24 + capacity] do
    let expected := if 16 ≤ i && i < 24 then UInt8.ofNat (retained >>> (8 * (i - 16)))
      else if 24 ≤ i && i < 24 + retained then before (i + skipped) else before i
    unless after i == expected do
      throw (IO.userError s!"wrong byte {i} in case {serial}")

def main : IO Unit := do
  let mut tests := 0
  for n in [0,1,2,3,8,31,256,1024,4096,8192] do
    for count in [0,1,2,n / 2,n - 1,n,n + 1,2^64 - 1] do
      for mixed in [false,true] do
        tests := tests + 1
        check tests n count mixed
  IO.println s!"REFERENCE PASS {tests} QUIC event removal cases"
