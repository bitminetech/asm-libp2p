import Reference.PromiseKeep

open Libp2p.PromiseKeep

private def save (writes : List (Word × Word)) (address value : Word) :=
  (address,value) :: writes

private def check (slot mode : Nat) : Bool := Id.run do
  let n := slot % 32 + 1
  let data : Bytes := fun i => if i < n then BitVec.ofNat 8 (i * 37 + slot) else 0xaa
  let mut rows := []
  let mut expected := []
  for j in [:1024] do
    let vacant := j != slot && (j % 4 == 0 || mode == 0)
    let shorterOrLonger := j != slot && (j % 4 == 1 || mode == 1)
    let damaged := (j == slot && mode == 3) || (j != slot && j % 4 == 2)
    let peer := if vacant then free else BitVec.ofNat 64 j
    let length := if vacant then 0x9595959595959595#64 else BitVec.ofNat 64 (if shorterOrLonger then 33 - n else n)
    let pos := (j + slot / 32) % n
    let stored : Bytes := fun i =>
      if vacant || n ≤ i then 0x95 else if damaged && i == pos then data i ^^^ 1 else data i
    rows := (⟨peer,length,stored⟩ : Entry) :: rows
    if !vacant && !shorterOrLonger && !damaged then
      expected := (BitVec.ofNat 64 (8 + 56 * j),free) :: expected
  let q : Request := ⟨n,data,rows.reverse⟩
  return reference save 8 q [] == expected

def main : IO Unit := do
  let mut cases := 0
  for slot in [:1024] do
    for mode in [:4] do
      unless check slot mode do
        throw <| IO.userError s!"incorrect retirement at slot {slot}, mode {mode}"
      cases := cases + 1
  IO.println s!"promise cleanup passed {cases} cases"
