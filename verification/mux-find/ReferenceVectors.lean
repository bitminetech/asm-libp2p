import Reference.MuxFind
open Libp2p.MuxFind

def main : IO Unit := do
  let mut cases := 0
  for n in [0:38] do
    for seed in [0:8] do
      for side in [0:2] do
        for hit in [0:n+1] do
          let key := BitVec.ofNat 64 (if seed < 2 then seed else 2^64 + 1 - seed)
          let base := 2016 - (seed % 2)*8
          let index := fun i => (i*13 + seed*7) % 37
          let rows := (List.range n).map fun i =>
            let ok := i = hit ∨ (i > hit ∧ i % 2 = 1)
            let id := if ok ∨ i % 2 = 1 then key else key ^^^ (1#64 <<< (seed * 9))
            let localBit := if ok ∨ i % 2 = 0 then side else 1-side
            Entry.mk (index i) id ((-2#64) ||| BitVec.ofNat 64 localBit)
          let q : Request := ⟨2016 + 368*37,base,37,key,BitVec.ofNat 64 side,rows⟩
          let want := if hit < n then base + index hit * 368 else 0
          unless (reference q).toNat == want do
            throw <| IO.userError "first matching stream differs from expected slot"
          cases := cases + 1
  IO.println s!"MuxFind reference passed {cases} cases"
