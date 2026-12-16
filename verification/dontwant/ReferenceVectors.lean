import Reference.Dontwant

open Libp2p.Dontwant

private def sample (n slots peer mode : Nat) : Bool := Id.run do
  let bytes := (List.range n).map fun j => UInt8.ofNat (j * 137 + peer + mode)
  let buffer := ByteArray.mk (bytes ++ List.replicate (32-n) 0xa5).toArray
  let now : Word := if mode ≥ 4 then 1 else 100
  let ttl : Word := if mode == 3 then 0 else 5
  let goal := if mode == 0 then 0 else if mode % 2 == 0 then slots-1 else slots/2
  let mut rows := []
  for i in [:slots] do
    let mut data := ByteArray.mk (bytes ++ List.replicate (32-n) 0x7e).toArray
    let mut age : Word := 4
    let mut len := n
    if i != goal then
      if i % 3 == 0 then len := 0
      else if i % 3 == 1 then age := 5
      else data := data.set! (n-1) (data[n-1]! ^^^ 1)
    else if mode == 1 then age := 5
    else if mode == 5 then age := -1
    else if mode == 6 then len := (n+1)%33
    else if mode == 7 then data := data.set! 0 (data[0]! ^^^ 1)
    if h : len ≤ data.size then
      rows := (⟨now-age,data,len,h⟩ : Entry) :: rows
    else return false
  if h : n ≤ buffer.size then
    let q : Request := ⟨2048+3*slots*48,2048,3,peer,now,ttl,rows.reverse,buffer,n,h⟩
    return reference q == (if slots != 0 && (mode == 0 || mode == 2 || mode == 4) then 1 else 0)
  return false

def main : IO Unit := do
  let mut count := 0
  for n in [1:33] do
    for slots in [0,1,2,7,31] do
      for peer in [:3] do
        for mode in [:8] do
          unless sample n slots peer mode do
            throw (IO.userError s!"ring case {n} {slots} {peer} {mode} failed")
          count := count + 1
  IO.println s!"PASS {count} ring cases"
