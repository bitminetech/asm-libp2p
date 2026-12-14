import Reference.OnSent

open Libp2p.OnSent

def main : IO Unit := do
  let values : List Nat := [0, 1, 2, 3, 2^32-1, 2^32, 2^63, 2^64-2, 2^64-1]
  let cases : List (Nat × Nat × Bool) := [
    (0, 0, true), (2^32, 0, false), (2^32+1, 1, false),
    (2^64-2^32+2, 2, true), (2^64-2*2^32+2, 2, false),
    (2^64-2^32+3, 0, false), (2^64-1, 0, false)]
  let mut tests := 0
  for (handle, slot, live) in cases do
    let addr := 2016 + slot * 1680 + 144
    for old in values do
      for count in values do
        let input : Input := ⟨⟨2016, 3⟩, ⟨BitVec.ofNat 64 handle, BitVec.ofNat 64 count⟩⟩
        let words := fun i => BitVec.ofNat 64 (if i = addr then old else
          if i = 2016 then 2^32 else if i = 3696 then 1 else if i = 5376 then 2^64-1 else 0)
        let correct := match reference input words with
          | none => !live
          | some u => live && u.address == addr && u.value.toNat == old - count
        unless correct do
          throw (IO.userError s!"SENT mismatch for handle {handle}, in flight {old}, sent {count}")
        tests := tests + 1
  IO.println s!"REFERENCE PASS {tests} sent byte accounting vectors"
