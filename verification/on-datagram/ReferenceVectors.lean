import Reference.OnDatagram

open Libp2p.OnDatagram

def main : IO Unit := do
  let mut cases := 0
  for size in [16,24,32,56,64,72,80,120,128,136,144,256,1280,1536,4096,65600] do
    let rooms := [0,1,7,8,15,size-8,size-1,size,size+1,size+8,size+32]
    for offset in [24:65:8] do
      for count in [0:129:32] do
        for room in rooms do
          let cursor := offset + count
          let payload := fun i => ~~~(BitVec.ofNat 64 ((i+3) * 0x102030405060708 + cases))
          let q : Request := ⟨cursor+room,offset,count,(size-16)/8,payload⟩
          let before := fun k => BitVec.ofNat 64 (if k = 0 then q.extent else if k = 8 then offset
            else if k = 16 then count else (k / 8 + 1) * 41 + 17)
          let init := (Array.range (cursor/8 + size/8 + 6)).map fun i => before (i*8)
          let out := appendRecord (fun (a : Array U64) p v => a.setIfInBounds (p.toNat / 8) v) 0 q init
          unless status q == (if room < size then 1 else 0) do
            throw <| IO.userError "datagram receive capacity"
          for i in [0:out.size] do
            unless out[i]! == reference q before (i*8) do
              throw <| IO.userError "datagram receive contents"
          cases := cases + 1
  IO.println s!"OnDatagram reference passed {cases} cases"
