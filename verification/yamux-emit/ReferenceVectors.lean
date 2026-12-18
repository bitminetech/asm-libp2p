import Reference.YamuxEmit

open Libp2p Libp2p.YamuxEmit

private def chunk (i n len : Nat) : Chunk :=
  let h : HeapFree.Request := ⟨8192,12,4096 - i*1024,some ⟨i*2048,10⟩,
    fun p => if i = 1 && p = 0 then 0x10000000a else 10,
    fun _ => none, fun _ => none, fun k => if i = 1 && k = 10 then some 0 else none⟩
  ⟨h,word (3+len),3,word (len + if i+1 < n then 19 else 0),
    if i+1 < n then 10256 else -1⟩

abbrev Trace := List (Nat × List Nat)

private def frame (offset kind flags n : Nat) : Nat × List Nat :=
  (offset,[0,kind,0,flags,137,171,205,239,n/16777216,n/65536%256,n/256%256,n%256])

private def oracle (flags n len window room pending skip : Nat) : Trace × Nat × Nat := Id.run do
  let mut f := flags+1
  let mut used := 0
  let mut frames : Trace := []
  if f.testBit 5 then
    if room < 12 then return ([],f,0)
    return ([frame skip 1 8 0],f+256,12)
  if f.testBit 1 || f.testBit 2 then
    if room < 12 then return ([],f,0)
    frames := [frame skip 1 (if f.testBit 2 then 2 else 1) 0]
    used := 12
    f := f - (f &&& 6)
  if pending >= 65536 then
    if used+12 > room then return (frames,f,used)
    frames := frames ++ [frame (skip+used) 1 0 pending]
    used := used+12
  let mut credit := window
  for j in [:n] do
    if credit == 0 || used+12 >= room then return (frames,f,used)
    let left := if j == 0 then len else 19
    let k := min left (min credit (room-used-12))
    frames := frames ++ [frame (skip+used) 0 0 k]
    used := used+12+k
    credit := credit-k
    if k < left then return (frames,f,used)
  if f.testBit 3 && !f.testBit 4 then
    if used+12 > room then return (frames,f,used)
    frames := frames ++ [frame (skip+used) 1 4 0]
    used := used+12
    f := f+16
  if f.testBit 4 && f.testBit 6 then f := f+256
  return (frames,f,used)

def main : IO Unit := do
  let mut count := 0
  for flags in [0,2,4,32,42,8,72,24,80,76,6] do
    for pending in [65535,65536,0x1020304] do
      for n in [:3] do
        for len in (if n == 0 then [1] else [1,8,17,963]) do
          for w in (if n == 0 then [0] else [0,1,19,2048]) do
            for room in [0,11,12,13,23,24,25,35,36,37,48,49,97,2048] do
              let skip := count % 8
              let q : Request := ⟨12288,2048,4464,word skip,word room,0x89abcdef⟩
              let s : Cursor := ⟨word (flags+1),3,word pending,2345,word w,
                (List.range n).map (fun i => chunk i n (if i == 0 then len else 19)),0⟩
              let got := reference q s
              let frames := got.records.map fun r =>
                (r.pos.toNat,(Header.bytes q r.header).map BitVec.toNat)
              unless (frames,got.flags.toNat,got.used.toNat) == oracle flags n len w room pending skip do
                throw <| IO.userError s!"yamux-emit failed {flags} {pending} {n} {len} {w} {room} {skip}"
              count := count+1
  IO.println s!"yamux-emit reference passed {count} cases"
