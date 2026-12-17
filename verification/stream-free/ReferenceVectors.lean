import Reference.StreamFree

open Libp2p.StreamFree

private def node (i : Nat) (live : Bool := true) : Libp2p.HeapFree.Request :=
  let old := if i = 0 then none else some (128*(i-1))
  ⟨8192,16,65536-64*i,if live then some ⟨128*i,6⟩ else none,
    fun pos => if pos/128 < i && pos%128 == 0 then 0x100000006 else 6,
    fun pos => if pos ≥ 128 then some (pos-128) else none,
    fun _ => none,fun k => if k = 6 then old else none⟩

private def sample (links depth owned kind bits : Nat) : Bool := Id.run do
  let rpc := owned % 2
  let count := depth + rpc + owned/2
  let queue := (List.range depth).map fun i => node i
  let tail := if depth = 0 then -1 else word (8192 + 128*(depth-1) + 16)
  let q : Request := ⟨⟨node 0,queue,4464,0x8000000000000081⟩,node depth (rpc == 1),
    node (depth+rpc) (owned ≥ 2),2048,0,4096,4,5632,2,word (kind%4),if kind < 4 then 1 else -1,
    if links%2 = 1 then 0 else -1,if links ≥ 2 then 2 else -1,tail,word (depth*16),0xffffffff,
    word (1+links%2+links/2),if bits.testBit 0 then 1 else -1,if bits.testBit 1 then 1 else 0,
    if bits.testBit 2 then 1 else 2,if bits.testBit 3 then 1 else -1,-1⟩
  let write := fun (m : List (Nat × Word)) (a v : Word) => (a.toNat,v)::m
  let out := reference write (fun m _ => m) id id 0 q []
  let read := fun (a : Nat) => out.lookup a
  unless read 4464 == some 0xffffffff && read 4488 == some q.reset.flags &&
      read 4560 == some tail && read 4568 == some q.bytes &&
      read (if links%2 = 1 then 4208 else 3568) == some q.next &&
      read 4952 == (if links ≥ 2 then some q.prev else none) &&
      read 3576 == some (q.live-1) && read 3592 == some (-1) &&
      read 3512 == some (if bits.testBit 1 then -1 else 0) do return false
  if depth > 0 && read 4552 != some (-1) then return false
  if kind == 1 || kind == 2 then
    unless read 5896 == some (if bits.testBit 2 then -1 else 2) &&
        read 5904 == some (-1) && read 5888 == some (if bits.testBit 2 then ~~~14 else -1) do
      return false
  else if (read 5896).isSome || (read 5904).isSome || (read 5888).isSome then return false
  if count == 0 then return (read 1976).isNone && (read 1640).isNone
  unless read 1976 == some (word (65536-64*count)) &&
      read 1640 == some (word (128*(count-1))) do return false
  for n in [:count] do
    let a := 8192+128*n
    unless read a == some 0x100000006 &&
        read (a+8) == some (if n = 0 then -1 else word (128*(n-1))) &&
        read (a+16) == some (if n+1 = count then -1 else word (128*(n+1))) do return false
  return true

def main : IO Unit := do
  let mut count := 0
  for l in [:4] do
    for d in [:5] do
      for o in [:4] do
        for k in [:8] do
          for b in [:16] do
            unless sample l d o k b do throw <| IO.userError s!"StreamFree mismatch {l} {d} {o} {k} {b}"
            count := count+1
  IO.println s!"StreamFree Lean reference passed {count} cases"
