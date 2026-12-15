import Reference.PromiseAdd

open Libp2p.PromiseAdd

private def save (writes : List (Word × Word)) (address value : Word) :=
  writes ++ [(address,value)]

private def idWord (slot n start : Nat) : Word :=
  (List.range 8).foldl (fun w j =>
    let pos := start + j
    let v := if pos < n then (pos * 29 + slot) % 256 else 0
    w + (BitVec.ofNat 64 v <<< (8*j))) 0

def main : IO Unit := do
  let mut cases := 0
  for slot in [:1025] do
    for mode in [:4] do
      let n := if mode == 0 then 1 else if mode == 1 then 32 else 1 + (slot + mode) % 32
      let peer := BitVec.ofNat 64 (slot % 128)
      let now := if mode == 3 then -9#64 else BitVec.ofNat 64 (31 + slot)
      let owners := (List.range 1024).map fun j =>
        if j == slot || (j > slot && mode == 2) then free else BitVec.ofNat 64 j
      let q : Request := ⟨peer,now,BitVec.ofNat 64 n,idWord slot n 0,idWord slot n 8,
        idWord slot n 16,idWord slot n 24,11,owners⟩
      let row := BitVec.ofNat 64 (8 + 56 * slot)
      let expected := if slot == 1024 then [] else
        [(row,peer),(row+8,now+11),(row+16,q.length),(row+24,q.id0),
          (row+32,q.id1),(row+40,q.id2),(row+48,q.id3)]
      unless reference save 8 q [] == expected do
        throw <| IO.userError s!"incorrect insertion at slot {slot}, mode {mode}"
      cases := cases + 1
  IO.println s!"promise insertion passed {cases} cases"
