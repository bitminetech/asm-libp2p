import Reference.ActionReserve

open Libp2p.ActionReserve

def main : IO Unit := do
  let mut cases := 0
  let lengths := [16,24,32,40,48,56,64,72,256,1024,2^64-8]
  let rooms := [0,1,15,16,31,32,55,56,63,64,1023,1024,1025]
  for (length,i) in lengths.zipIdx do
    for offset in [24:65:8] do
      for count in [0:129:32] do
        for (room,j) in rooms.zipIdx do
          let q : Request := ⟨offset+count+room,offset,count,(length-16)/8,BitVec.ofNat 64 ((i+j)%6+1)⟩
          let before := fun k => BitVec.ofNat 64 (k + 17)
          unless q.length == length && status q == (if room < length then 1 else 0) do
            throw <| IO.userError "ActionReserve capacity"
          let initial := (Array.range 175).map fun i => before (i*8)
          let result := appendRecord
            (fun (a : Array (BitVec 64)) p v => a.setIfInBounds (p.toNat / 8) v) 0 q initial
          for k in [0:1400:8] do
            let expect := if room < length then before k else
              if k = 16 then BitVec.ofNat 64 (count+length)
              else if k = offset+count then BitVec.ofNat 64 length
              else if k = offset+count+8 then q.kind
              else if offset+count ≤ k && k < offset+count+length then 0 else before k
            unless reference q before k == expect && result[k/8]! == expect do
              throw <| IO.userError "ActionReserve encoding"
          cases := cases + 1
  IO.println s!"ActionReserve Lean reference passed {cases} cases"
