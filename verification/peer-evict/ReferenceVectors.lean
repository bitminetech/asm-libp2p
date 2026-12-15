import Reference.PeerEvict

open Libp2p.PeerEvict

private def record (mode i : Nat) : Entry :=
  let kind := mode % 6
  let state := if kind == 0 then 4294967295 else if kind ≤ 2 then 2 else (i+mode)%5
  let ex := if kind == 1 then 2^64-1 else if kind == 2 then 0 else
    (mode+i)%2 * 2^63 + (mode*17+i*3)%13
  ⟨BitVec.ofNat 32 state, BitVec.ofNat 64 ex⟩

private structure Writes where
  valid : Bool
  count : Nat

private def check (n mode topics : Nat) : Bool := Id.run do
  let q : Request := ⟨⟨topics⟩,n,record mode⟩
  let mut answer := 0
  let mut least := -1#64
  for i in [:n] do
    let p := record mode i
    if p.state == 2 && (answer == 0 || p.expires < least) then
      answer := i+1
      least := p.expires
  let k := answer - 1
  let width := topics * 8
  let setState := fun (w : Writes) (a : Word) (v : BitVec 32) =>
    Writes.mk (w.valid && w.count == 0 && a.toNat == 1028 + k*184 && v == 0) 1
  let store := fun (w : Writes) (a v : Word) =>
    Writes.mk (w.valid && w.count > 0 && a.toNat == 16777216 + (k*width+w.count-1)*8 && v == 0)
      (w.count+1)
  let w := reference setState store 16777216 1024 q ⟨true,0⟩
  return (result q).toNat == answer && w.valid && w.count == (if answer == 0 then 0 else width+1)

private def runCases : IO Unit := do
  let mut cases := 0
  for n in [:65] do
    for mode in [:96] do
      unless check n mode (mode%11+1) do
        throw <| IO.userError s!"peer eviction mismatch {n} {mode}"
      cases := cases + 1
  unless check 1 1 4096 && check 65535 95 1 do
    throw <| IO.userError "peer eviction limit mismatch"
  IO.println s!"peer eviction passed {cases+2} cases"

def main : IO Unit := do
  -- The full 65,535-slot reference scan needs Lean's configured worker stack.
  let worker ← IO.asTask runCases (prio := .dedicated)
  IO.ofExcept worker.get
