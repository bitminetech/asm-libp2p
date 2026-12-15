import Reference.SeenDropTail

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
  let ring : Libp2p.SeenDropTail.Request := ⟨request,(target+used)%(n/2),used,n/2⟩
  if Libp2p.SeenDropTail.oldest ring != target then return false
  let actual := Libp2p.SeenDropTail.reference ring
    (fun xs a v => (xs.1.set! (a.toNat/4) v,xs.2))
    (fun xs a v => (xs.1,if a == 4096 then v else 0xffff)) 0 4096 (cells,word used)
  return actual == (expected,word (used-1)) && found == (used != 0)

def main : IO Unit := do
  let mut cases := 0
  for n in [2,4,6,10,16,28,32] do
    for len in [:33] do
      for mode in [:4] do
        for target in [:n/2] do
          unless check n len mode target do
            throw (IO.userError s!"seen-drop-tail {n} {len} {mode} {target}")
          cases := cases + 1
  IO.println s!"PASS {cases} seen-drop-tail cases"
