import Reference.QuicEmit

open Libp2p Libp2p.QuicEmit

private def pick : StreamHandle.Selection 200728 :=
  ⟨⟨.stream,2048,4⟩,rfl,⟨by decide,by decide,by decide,by decide⟩,1,by decide,by decide⟩

private def chunk (i n len : Nat) : Chunk :=
  let h : HeapFree.Request := ⟨4096,17,131072 - i*32768,some ⟨i*65536,15⟩,
    fun p => if i = 1 && p = 0 then 0x10000000f else 15,
    fun _ => none, fun _ => none, fun k => if i = 1 && k = 15 then some 0 else none⟩
  ⟨h,word (3+len),3,word (len + if i+1 < n then 19 else 0),
    if i+1 < n then 69648 else -1⟩

abbrev Event := Nat × Nat × Nat × Nat × Nat

private def observe : Record → Event
  | .reset r => (6,r.header.count.toNat,32,r.stream.toNat,0)
  | .start r c tag => (3,r.header.count.toNat,r.request.size.toNat,c.toNat,tag.toNat)
  | .data r w _ t => (4,r.header.count.toNat,r.request.size.toNat,w.toNat,(ChunkTake.count t).toNat)
  | .close r w => (5,r.header.count.toNat,r.request.size.toNat,w.toNat,0)

private def oracle (flags id n len window room : Nat) : List Event × Nat × Nat := Id.run do
  let mut f := flags + 1
  let mut used := 65536-room
  let mut events : List Event := []
  if f.testBit 5 then
    if id != 0 then
      if room < 32 then return ([],f,1)
      events := [(6,used,32,id,0)]
    return (events,f+256,0)
  if f.testBit 1 then
    if room < 32 then return ([],f,1)
    events := [(3,used,32,0xa1b2c3d4e5f60711,0x1234567800000001)]
    used := used+32
    f := f-2
  if id == 0 then return (events,f,0)
  let mut credit := window-7
  for j in [:n] do
    let mut left := if j == 0 then len else 19
    while left != 0 do
      if credit == 0 then return (events,f,0)
      if used+40 >= 65536 then return (events,f,1)
      let k := [left,credit,16384,65536-used-40].foldl Nat.min left
      let size := 32 + ((k+7)/8)*8
      events := events ++ [(4,used,size,id,k)]
      used := used+size
      credit := credit-k
      left := left-k
  if f.testBit 3 && !f.testBit 4 then
    if used+24 > 65536 then return (events,f,1)
    events := events ++ [(5,used,24,id,0)]
    f := f+16
  if f.testBit 4 && f.testBit 6 then f := f+256
  return (events,f,0)

def main : IO Unit := do
  let mut count := 0
  for flags in [0,2,32,42,8,72,24,80] do
    for id in [0,12345] do
      for n in [:3] do
        for len in (if n == 0 then [1] else [1,8,17,16385,32725]) do
          for w in (if n == 0 then [6] else [6,7,8,24,16391,65536]) do
            for room in [0,16,24,32,40,48,72,80,96,120,16432,65536] do
              let q : Request := ⟨200728,pick,0x12345678,0xa1b2c3d4e5f60711,word id,word w,135168⟩
              let s : Cursor := ⟨⟨65560,24,word (65536-room)⟩,word (flags+1),7,
                (List.range n).map fun i => chunk i n (if i == 0 then len else 19)⟩
              let got := reference q s
              unless (got.records.map observe,got.flags.toNat,got.full.toNat) == oracle flags id n len w room do
                throw <| IO.userError s!"quic-emit failed {flags} {id} {n} {len} {w} {room}"
              count := count+1
  IO.println s!"quic-emit reference passed {count} cases"
