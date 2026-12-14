import Reference.StreamFailed

open Libp2p.StreamFailed

def main : IO Unit := do
  let mut cases := 0
  let rooms := [0,1,7,8,15,16,24,31,32,33,127]
  for salt in [0,1,41,2^63] do
    for offset in [24:65:8] do
      for count in [0:129:32] do
        for (room,j) in rooms.zipIdx do
          let handle := BitVec.ofNat 64 (2^64 - 1 - (offset * 3 + count + j + salt))
          let value := if j % 2 = 1 then 0 else BitVec.ofNat 64 (2^64 - 1 - count)
          let q : Input := ⟨offset+count+room,offset,count,handle,value⟩
          let before := (Array.range 48).map fun i => BitVec.ofNat 64 (i * 41 + 17)
          let result := update
            (fun (a : Array U64) p v => a.setIfInBounds (p.toNat / 8) v) 0 q before
          unless status q == (if room < 32 then 1 else 0) do
            throw <| IO.userError "stream failure capacity"
          for i in [0:48] do
            let k := i*8
            let expected := if room < 32 then before[i]! else
              if k = 16 then BitVec.ofNat 64 (count+32)
              else if k = offset+count then 32
              else if k = offset+count+8 then 12
              else if k = offset+count+16 then handle
              else if k = offset+count+24 then value else before[i]!
            unless result[i]! == expected do
              throw <| IO.userError "stream failure encoding"
          cases := cases + 1
  IO.println s!"StreamFailed Lean reference passed {cases} cases"
