import Reference.AllocSlot

open Libp2p.AllocSlot

private def save (writes : List (Word × Word)) (address value : Word) :=
  (address,value) :: writes

private def check (width slot mode : Nat) : Bool := Id.run do
  let n := if mode == 3 then slot else 256
  let off := (mode + 1)*8
  let mut heads := []
  for j in [:n] do
    let gen := if mode == 0 then 4294967295 else if mode == 1 then 4294967294 else j
    let busy := if j == slot || (j > slot && mode == 2) then 0 else if j % 2 == 1 then 4294967295 else 1
    heads := BitVec.ofNat 64 (busy * 4294967296 + gen) :: heads
  let q : Request := ⟨off,width / 8 - 1,heads.reverse⟩
  let actual := reference save 256 8 q []
  if slot >= n then return actual == [(8,0)]
  let result := off + slot * width
  let pos := 256 + result
  let gen := if mode == 0 then 0 else if mode == 1 then 4294967295 else slot+1
  let mut expected := [(BitVec.ofNat 64 pos, BitVec.ofNat 64 (4294967296+gen))]
  for word in [1:width/8] do
    expected := (BitVec.ofNat 64 (pos+8*word),0) :: expected
  return actual == ((8,BitVec.ofNat 64 result) :: expected)

def main : IO Unit := do
  let mut cases := 0
  for width in [96,184,368,1680] do
    for slot in [:257] do
      for mode in [:4] do
        unless check width slot mode do
          throw <| IO.userError s!"allocation mismatch stride {width} slot {slot} mode {mode}"
        cases := cases + 1
  IO.println s!"slot allocation passed {cases} cases"
