import Reference.IdxAdd

open Libp2p.IdxAdd

def sample (n : Nat) (hash : BitVec 64) (skip : Nat) : Bool :=
  let entry := if skip % 2 == 1 then 0xffffff else 0
  let q : Request := ⟨n,hash,entry⟩
  let first := hash.toNat % n
  let pos := (first + skip) % n
  let cells : Cells := fun i =>
    if i == pos || (skip + 1 < n && i == (pos+1) % n) then 0 else BitVec.ofNat 32 (0x80000002+i)
  let path := visits q cells
  path.length == skip + 1 && path.getLast? == some pos &&
    reference q cells pos == BitVec.ofNat 32 (entry + 1)

def main : IO Unit := do
  let mut cases := 0
  for n in [1:65] do
    for hash in [0, n-1, n, n+1, 2^63, 2^64-1] do
      for skip in [:n] do
        unless sample n (BitVec.ofNat 64 hash) skip do
          throw <| IO.userError s!"Index insertion mismatch for slots {n}, hash {hash}, skip {skip}"
        cases := cases + 1
  IO.println s!"IdxAdd Lean reference passed {cases} cases"
