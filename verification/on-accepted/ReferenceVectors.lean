import Reference.OnAccepted
open Libp2p
open Libp2p.HeapAlloc

private abbrev Log := List (Word × Word)
private def store (m : Log) (a x : Word) := (a,x)::m

private def sample (vacancy mode seed room prior : Nat) : Bool := Id.run do
  let top := if mode == 1 then 16 else 18
  let cap := 2^top
  let n := if vacancy == 4 then 0 else 3
  let gen := if seed == 2 then 4294967295 else seed*111
  let now : Word := if seed == 2 then -4 else word (seed*47)
  let flags := word 0
  let live := word (if vacancy < n then n-1 else n)
  let heads := (List.range n).map fun i => word (gen + if i == vacancy then 0 else 3*4294967296)
  let order := if mode == 5 then 18 else if mode == 1 then 16 else 17
  let pos := if mode == 3 then cap/2 else 0
  let used := if mode == 0 then cap else if mode == 4 then 0 else cap-2^order
  let heap : Request := ⟨7168,top,used,65552,
    fun k => if mode != 0 && k == order then some pos else none,
    fun x => if mode == 4 && x == 0 then some (cap/2) else none⟩
  let q : ConnNew.Request := ⟨⟨2048,209,heads⟩,heap,flags,now,31,live⟩
  let reserve := AllocSlot.reference store 0 8 q.table
  let run := HeapAlloc.expected store 0 16 heap
  let actual := ConnNew.reference store reserve run 0 8 q []

  let row := 2048+vacancy*1680
  let liveRow := vacancy < n && mode ≥ 2
  let tag := fun x => if mode ≥ 4 && x == cap/2 then HeapFree.freeTag 17 else 0
  let first := fun k => if mode ≥ 4 && k == 17 then some (cap/2) else none
  let release : HeapFree.Request := ⟨7168,top,used+2^17,some ⟨pos,17⟩,tag,
    fun _ => none,fun _ => none,first⟩
  let free : ConnFree.Request := ⟨release,row,n⟩
  let token := -1 - word seed
  let r : OnAccepted.Request := ⟨q,free,24+prior+room,prior,token,2,0x44332211,0x88776655,word seed⟩
  let undo := ConnFree.reference store (fun m a => store m a 0) id 0 free
  let base := 400000
  let dest := word (base+24+prior)
  let count := word (base+16)
  let result := OnAccepted.reference store undo 0 (word base) r actual
  if !liveRow then
    let edits := if room < 24 then [] else
      [(count,word (prior+24)),(dest+16,token),(dest+8,3),(dest,24)]
    return ConnNew.offset q == 0 && result == edits ++ actual
  let head := word (3*2^32+(gen+1)%2^32)
  let slot := word row
  let setup := [(slot,head),(slot+56,word seed),(slot+48,0x88776655),
    (slot+40,0x44332211),(slot+32,2)] ++ actual
  if room < 32 then
    return ConnNew.offset q == slot && result == undo setup
  let handle := word (((gen+1)%2^32)*2^32+vacancy)
  return ConnNew.offset q == slot && result == [(count,word (prior+32)),
    (dest+24,handle),(dest+16,token),(dest+8,2),(dest,32)] ++ setup

def main : IO Unit := do
  let mut count := 0
  for vacancy in [:5] do
    for mode in [:6] do
      for seed in [:3] do
        for room in [:49] do
          for prior in [0,24] do
            unless sample vacancy mode seed room prior do
              throw (IO.userError s!"on-accepted {vacancy} {mode} {seed} {room} {prior}")
            count := count+1
  IO.println s!"on-accepted: {count} cases passed"
