import Reference.MplexEmit

open Libp2p Libp2p.MplexEmit

private def chunk (i n len : Nat) : Chunk :=
  let h : HeapFree.Request := ⟨8192,12,4096 - i*1024,some ⟨i*2048,10⟩,
    fun p => if i = 1 && p = 0 then 0x10000000a else 10,
    fun _ => none, fun _ => none, fun k => if i = 1 && k = 10 then some 0 else none⟩
  ⟨h,word (3+len),3,word (len + if i+1 < n then 19 else 0),
    if i+1 < n then 10256 else -1⟩

abbrev Trace := List (Nat × List Nat)


private def varint (x : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if x < 128 then [x] else (128 + x % 128) :: varint (x / 128) n

private def oracle (flags id n len room skip : Nat) : Trace × Nat × Nat := Id.run do
  let mut frames : Trace := []
  let mut used := 0
  let mut f := flags
  let header := fun tag k => varint (8*id+tag) 10 ++ varint k 10
  let side := flags % 2
  if f.testBit 5 then
    if room < 16 then return ([],f,0)
    let h := header (5+side) 0
    return ([(skip,h)],f+256,h.length)
  if f.testBit 1 then
    if room < 48 then return ([],f,0)
    let nm := (toString id).toList.map Char.toNat
    let h := header 0 nm.length ++ nm
    frames := [(skip,h)]
    used := h.length
    f := f-2
  for j in [:n] do
    if room-used < 17 then return (frames,f,used)
    let left := if j == 0 then len else 19
    let k := min left (room-used-16)
    let h := header (1+side) k
    frames := frames ++ [(skip+used,h)]
    used := used+h.length+k
    if k < left then return (frames,f,used)
  if f.testBit 3 && !f.testBit 4 then
    if room-used < 16 then return (frames,f,used)
    let h := header (3+side) 0
    frames := frames ++ [(skip+used,h)]
    used := used+h.length
    f := f+16
  if f.testBit 4 && f.testBit 6 then f := f+256
  return (frames,f,used)

def main : IO Unit := do
  let mut count := 0
  for flags in [0,1,3,32,43,8,73,24,80,75] do
    for id in [0,9,10,15,16,2048,0x1fffffffffffffff] do
      for n in [:3] do
        for len in (if n == 0 then [1] else [1,127,128,963]) do
          for room in [0,15,16,17,18,31,32,47,48,49,97,143,144,2048] do
            let skip := count % 8
            let q : Request := ⟨12288,2048,4464,word skip,word room,word id⟩
            let s : Cursor := ⟨word flags,
              (List.range n).map (fun i => chunk i n (if i == 0 then len else 19)),0⟩
            let got := reference q s
            let frames := got.records.map fun r =>
              let body := match r.body with
                | .streamName => name q
                | _ => []
              (r.pos.toNat,(Header.bytes q r.header ++ body).map BitVec.toNat)
            unless (frames,got.flags.toNat,got.used.toNat) == oracle flags id n len room skip do
              throw <| IO.userError s!"mplex-emit failed {flags} {id} {n} {len} {room} {skip}"
            count := count+1
  IO.println s!"mplex-emit reference passed {count} cases"
