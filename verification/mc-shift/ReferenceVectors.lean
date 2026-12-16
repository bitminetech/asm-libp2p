import Reference.McShift

open Libp2p.IdxDel

private def place (cells : Array Cell) (origin : Nat) (v : Cell) : Array Cell := Id.run do
  for d in [:cells.size] do
    let i := (origin + d) % cells.size
    if cells[i]! == 0 then return cells.set! i v
  return cells

private def check (n len mode target : Nat) : Bool := Id.run do
  let mut cells := Array.replicate n (0#32)
  let mut rows : Array Entry := #[]
  let used := if mode == 0 then 0 else if mode == 1 then n/2-1 else n/2
  for i in [:n/2] do
    let size := if mode == 2 then len else (len + 7*i) % 33
    let payload := (List.range size).map fun j =>
      UInt8.ofNat (if mode == 2 then len + j else i*53 + j*47 + len)
    let buf := ByteArray.mk (payload ++ List.replicate (32-size) 0xb7).toArray
    if h : size ≤ buf.size then
      rows := rows.push ⟨i,buf,size,h⟩
    else return false
    if (i + n/2 - target) % (n/2) < used then
      cells := place cells ((Libp2p.Hash.digest payload).toNat % n) (BitVec.ofNat 32 (i+1))
  let some victim := rows[target]? | return false
  let q : Request := ⟨n,96,victim,[]⟩
  let mut entries := []
  let mut expected := cells
  let mut found := false
  for d in [:n] do
    let i := (home q victim + d) % n
    let v := cells[i]!
    if v == 0 then break
    let some x := rows[v.toNat-1]? | return false
    entries := x :: entries
    if found then
      expected := place (expected.set! i 0) (home q x) v
    else if x.index == target then
      found := true
      expected := expected.set! i 0
  let request := { q with entries := entries.reverse }
  let heap : Libp2p.HeapFree.Request :=
    ⟨8192,16,65472,some ⟨0,6⟩,(fun i => if i == 64 then 0x100000006 else 6),
      fun _ => none, fun _ => none, fun i => if i == 6 then some 64 else none⟩
  let idx := 2048+n/2*96
  let ring : Libp2p.McDropTail.Request :=
    ⟨heap,request,2048,idx,n/2,(target+used)%(n/2),used⟩
  if Libp2p.McTail.tailIndex ring.capacity ring.head used != target then return false
  let row : Libp2p.McShift.Row := ⟨if mode == 3 then -1 else 10,heap,request⟩
  let live := if used = 0 then [] else row :: List.replicate (used-1) {row with stamp := 11}
  let cfg : Libp2p.McShift.Config := ⟨ring.head,n/2,2048,96,idx,heap.extent,15,5⟩
  let run := fun (c : Libp2p.McShift.Config) =>
    Libp2p.McShift.reference c
      (fun xs a v => if a.toNat ≥ 100000 then xs else (xs.1,(a.toNat,v) :: xs.2))
      (fun xs a v => (xs.1.set! ((a.toNat-idx)/4) v,xs.2)) 0 100000 id id id
      live (cells,([] : List (Nat × Word)))
  if mode != 3 && run {cfg with now := 14} != (cells,[]) then return false
  let actual := run cfg
  let writes : List (Nat × Word) := if used == 0 then [] else
    [(1552,word (used-1)),(2048+target*96+72,0),(1648,0),(8208,-1),(8200,-1),
      (8192,0x100000007),(1640,-1),(8256,6),(1976,65408)]
  return actual == (expected,writes) && found == (used != 0)

def main : IO Unit := do
  let mut cases := 0
  for n in [2,4,6,10,16,28,32] do
    for len in [:33] do
      for mode in [:4] do
        for target in [:n/2] do
          unless check n len mode target do
            throw (IO.userError s!"mc-shift {n} {len} {mode} {target}")
          cases := cases + 1
  IO.println s!"PASS {cases} mc-shift cases"
