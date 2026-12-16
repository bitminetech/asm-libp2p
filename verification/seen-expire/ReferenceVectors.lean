import Reference.SeenExpire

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
  let now : Word := if len % 5 == 0 then 0xfffffffffffffffe else 100
  let ttl : Word := if len % 7 == 0 then 0 else 12
  let drop := if len % 4 == 0 then 0 else if len % 4 == 1 then used else used / 2
  let cfg : Libp2p.SeenExpire.Config := ⟨(target+used)%(n/2),n/2,now,ttl⟩
  let mut schedule := []
  let mut expected := cells
  let mut last : Word := 0xffff
  for k in [:used] do
    let j := (target + k) % (n/2)
    let some victim := rows[j]? | return false
    let q : Request := ⟨n,96,victim,[]⟩
    let mut entries := []
    let mut found := false
    let before := expected
    for d in [:n] do
      let i := (home q victim + d) % n
      let v := before[i]!
      if v == 0 then break
      let some x := rows[v.toNat-1]? | return false
      entries := x :: entries
      if k < drop then
        if found then
          expected := place (expected.set! i 0) (home q x) v
        else if x.index == j then
          found := true
          expected := expected.set! i 0
    if k < drop then
      if !found then return false
      last := word j
    let stamp := if k < drop && len % 3 == 0 && ttl != 0 then 0xffffffffffffffff
                 else now - ttl + (if k == drop then 1 else 0)
    let row : Libp2p.SeenExpire.Row := ⟨stamp,{q with entries := entries.reverse}⟩
    schedule := row :: schedule
  let actual := Libp2p.SeenExpire.reference cfg
    (fun xs a v => (xs.1.set! (a.toNat/4) v,xs.2))
    (fun xs a v => if a == 4096 then (xs.1,v,xs.2.2)
                   else if a == 2056 then (xs.1,xs.2.1,v) else (xs.1,0xffff,0xffff))
    id 0 2048 4096 schedule.reverse (cells,word used,0xffff)
  return actual == (expected,word (used-drop),last)

def main : IO Unit := do
  let mut cases := 0
  for n in [2,4,6,10,16,28,32] do
    for len in [:33] do
      for mode in [:4] do
        for target in [:n/2] do
          unless check n len mode target do
            throw (IO.userError s!"seen-expire {n} {len} {mode} {target}")
          cases := cases + 1
  IO.println s!"PASS {cases} seen-expire cases"
