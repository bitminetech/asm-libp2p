import Reference.GSIDontWant

open Libp2p Libp2p.GSIDontWant

private def check (len mode first sender config room : Nat) : Bool := Id.run do
  let ids := (List.range len).map fun i => BitVec.ofNat 8 (i*137+first)
  let wire := [42,BitVec.ofNat 8 (len+2),10,BitVec.ofNat 8 len] ++ ids
  let total := len+7
  let order := if len ≤ 17 then 6 else 7
  let matrix := word (5504 + 64*(first%3))
  let base : Request :=
    ⟨if mode == 0 then 0 else 1024,if mode == 1 then 1023 else if mode == 2 then 1024 else -1,
      4096,word (4096+184*sender),matrix,192,word (config%2),if config ≥ 2 then 4 else 0,
      first%3,3,5504,73728,8000,ids,[]⟩
  let mut expected : List (Word × Word) := []
  let mut rows : List Entry := []
  let mut used := 0
  for i in [:5] do
    let g := (first + i)%10
    let peer := 4096+184 * i
    let off := 256*used
    let avail := used < room
    let heap : GSAlloc.Request :=
      ⟨8192,16,65536-(room-used)*2^order,total,
        fun k => if k == order && avail then some off else none,
        fun _ => if used+1 < room then some (off+256) else none⟩
    let free : HeapFree.Request :=
      ⟨8192,16,heap.used+2^order,some ⟨off,order⟩,fun _ => word order,
        fun _ => none,fun _ => none,fun _ => none⟩
    let tag := word ((if g == 7 then 2 else 1)*2^32 + 11 + i)
    let flags : Word := if g == 5 then 8 else if g == 6 then 2 else if g == 4 then 74 else 10
    let push : GSPush.Request := ⟨free,peer,tag,flags,if g == 8 then -1 else word i,2048,0,16,-1,word total⟩
    rows := rows ++ [⟨⟨parts base,heap,push⟩,if g == 9 then 1 else if g == 4 then 19 else 3⟩]
    if mode ≥ 2 && i != sender && g < 5 && !(g == 4 && config == 3) then
      expected := (word peer,if avail then word (8192+off+16) else 0) :: expected
      if avail then used := used+1
  let q := {base with rows}
  let visit := fun (a : Word) (n : Nat) (d : Word) (x : Entry) (xs : List (Word × Word)) =>
    let rpc := GSSendIds.rpc x.packet
    if d == matrix + word (192 * (5-n)) && a == word x.packet.push.peer &&
        GSSendIds.payload x.packet == wire && GSRpc.header rpc == [word (len+6) |>.truncate 8,26,word (len+4) |>.truncate 8]
    then (a,GSRpc.chunk rpc) :: xs else (0,0) :: xs
  let got := if active q then reference visit q q.start q.first q.rows [] else []
  return got == expected

def main : IO Unit := do
  let mut count := 0
  for len in [1,17,18,32] do
    for mode in [:4] do
      for first in [:10] do
        for sender in [:5] do
          for config in [:4] do
            for room in [0,1,4] do
              unless check len mode first sender config room do
                throw (IO.userError s!"gs-idontwant case {count} failed")
              count := count+1
  unless count == 9600 do throw (IO.userError "incomplete cases")
  IO.println s!"gs-idontwant reference: {count} cases passed"
