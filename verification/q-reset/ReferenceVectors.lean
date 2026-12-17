import Reference.QuicStreamReset

open Libp2p.QuicStreamReset

private def node (i : Nat) (live : Bool := true) : Libp2p.HeapFree.Request :=
  let old := if i = 0 then none else some (128*(i-1))
  ⟨8192,16,65536-64*i,if live then some ⟨128*i,6⟩ else none,
    fun pos => if pos/128 < i && pos%128 == 0 then 0x100000006 else 6,
    fun pos => if pos ≥ 128 then some (pos-128) else none,
    fun _ => none,fun k => if k = 6 then old else none⟩

private def sample (links depth owned kind bits mask space used : Nat) : Bool := Id.run do
  let rpc := owned % 2
  let count := depth + rpc + owned/2
  let queue := (List.range depth).map fun i => node i
  let tail := if depth = 0 then -1 else word (8192 + 128*(depth-1) + 16)
  let flags := 2^63 + mask%2 + mask/2%2*128 + mask/4%2*16 + mask/8%2*64
  let q : Libp2p.StreamFree.Request := ⟨⟨node 0,queue,4464,word flags⟩,node depth (rpc == 1),
    node (depth+rpc) (owned ≥ 2),2048,0,4096,4,5632,2,word (kind%4),if kind < 4 then 1 else -1,
    if links%2 = 1 then 0 else -1,if links ≥ 2 then 2 else -1,tail,word (depth*16),0xffffffff,
    word (1+links%2+links/2),if bits.testBit 0 then 1 else -1,if bits.testBit 1 then 1 else 0,
    if bits.testBit 2 then 1 else 2,if bits.testBit 3 then 1 else -1,-1⟩
  let write := fun (m : List (Nat × Word)) (a v : Word) => (a.toNat,v)::m
  let req : Libp2p.StreamKill.Request := ⟨q,if mask ≥ 16 then 3 else 1,
    ⟨24+used+space,24,used,0xfedcba9876543210,7⟩⟩
  let release := Libp2p.StreamFree.reference write (fun m _ => m) id id 0 q
  let mode := (depth + kind + mask + space + used/8) % 8
  let budget := [0,31,32,64][(depth + space + used/8) % 4]!
  let key := if mode = 0 then 4 else 2
  let handle := word (0xaabbccdd00000000 + key)
  let input : Request := ⟨⟨⟨word (24+used+budget),24,word used⟩,handle⟩,73968,73752,word key,4,
    if mode = 1 then 4 else 1,if mode = 2 then 0 else 1,
    if mode = 3 then handle ^^^ (1 <<< 32) else handle,req⟩
  let out := reference write (Libp2p.StreamKill.reference write release 80000 req) 0 input []
  if mode < 4 then return out.isEmpty
  let ev := out.filter fun w => 73752 ≤ w.1 && w.1 < 80000
  let dst := 73776+used
  if budget ≥ 32 then
    unless ev == [(dst+24,0),(dst+16,handle),(dst+8,6),(dst,32),(73768,word (used+32))] do
      return false
  else unless ev.isEmpty do return false
  let pos := 80024+used
  let action := out.filter fun w => 80000 ≤ w.1
  if kind%4 == 3 && mask.testBit 1 && mask/4%4 != 3 && space ≥ 24 then
    unless action == [(pos+16,0xffffffff00000001),(pos+8,15),(pos,24),(80016,word (used+24))] do
      return false
  else if kind%4 == 0 && mask.testBit 0 && mask ≥ 16 && space ≥ 32 then
    unless action == [(pos+16,0xfedcba9876543210),(pos+8,12),(pos,32),(80016,word (used+32)),
        (pos+24,7)] do return false
  else unless action.isEmpty do return false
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
  for d in [:5] do
    for k in [:8] do
      for mask in [:32] do
        for i in [:6] do
          let space := [0,23,24,31,32,64][i]!
          for used in [0,24] do
            unless sample ((d+i)%4) d (mask%4) k (mask%16) mask space used do
              throw <| IO.userError s!"QuicStreamReset mismatch {d} {k} {mask} {space} {used}"
            count := count+1
  IO.println s!"QuicStreamReset Lean reference passed {count} cases"
