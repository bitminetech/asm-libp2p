import Reference.ConnPending
open Libp2p.ConnPending

private def row (n hit mode i : Nat) : Entry :=
  let m := if i = hit then mode else if i % 2 = 1 then 6 else 0
  let mask := if 0 < m ∧ m < 6 then 2^m else if m = 6 then 24 else if m = 7 then 256 else 0
  let flags := BitVec.ofNat 64 mask ||| 0x80000000000000c1#64
  let recv := if m = 8 then 65536#64 else if m = 9 then -1#64 else 65535#64
  let queue := if 10 ≤ m ∧ m < 15 then BitVec.ofNat 64 (m-10) else -1#64
  let window := if m = 11 ∨ m = 15 then -1#64 else if m = 12 then 1#64 else 0#64
  ⟨(i*5 + n*7) % 17,flags,recv,queue,window⟩

def main : IO Unit := do
  let mut cases := 0
  for n in [0:18] do
    for hit in [0:n+1] do
      for mode in [0:16] do
        let rows := (List.range n).map (row n hit mode)
        for yamux in [0:2] do
          for ctrl in [0:3] do
            let q : Request := ⟨4096+17*368,4096,17,if yamux = 1 then -1 else -3,
              if ctrl = 1 then 1 else 0, if ctrl = 2 then 1 else 0,rows⟩
            let pending := ctrl != 0 || (hit < n &&
              ([1,2,3,5,7,8,9,11,12].contains mode || (yamux == 0 && 10 ≤ mode && mode < 15)))
            unless reference q == (if pending then 1 else 0) do
              throw <| IO.userError s!"readiness mismatch for case {cases}"
            cases := cases + 1
  IO.println s!"ConnPending reference passed {cases} cases"
