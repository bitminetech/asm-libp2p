import Reference.ScoreDuplicate

open Libp2p Libp2p.ScoreDuplicate

def check (status n hit mode mesh timing capped : Nat) : Bool :=
  let entries := (List.range n).map fun i => BitVec.ofNat 16 (if hit == 1 && i+1 == n then 257 else i)
  let cap : Word := if capped == 1 then 0x3fe0000000000000 else 0x4000000000000000
  let now := [109,110,111,2,99][timing]!
  let q : Request := ⟨83552,2,258,49520,50432,257,1,83456,entries,word status,word now,
    if timing == 3 then 0xfffffffffffffff8 else 100,10,if mode == 0 then 0 else 1,
    if mode == 1 then 0 else 1,if mode == 2 then 1 else 2,if mesh == 0 then 1 else 3,
    0,0x4000000000000000,0,cap,0⟩
  let one : Word := 0x3ff0000000000000
  let edits : List (Word × Nat × Word) :=
    if status == 0 && n < 12 && (hit == 0 || n == 0) then
      [(83520,8,word (1+(n+1)*2^32)),(word (83528+2*n),2,257)]
    else if status == 1 && mode == 3 && mesh == 1 && (timing < 2 || timing == 3) then
      [(83424,8,if capped == 1 then cap else one)]
    else if status == 2 && mode == 3 then [(83440,8,one)] else []
  let write := fun (m : List (Word × Nat × Word)) a x => (a,8,x)::m
  let half := fun (m : List (Word × Nat × Word)) a (x : BitVec 16) => (a,2,x.setWidth 64)::m
  [BehaviourPenalty.Profile.arm64,.x86_64,.riscv64].all fun p => reference p write half 0 q [] == edits

def main : IO Unit := do
  let mut cases := 0
  for status in [:4] do
    for n in [:13] do
      for hit in [:2] do
        for mode in [:4] do
          for mesh in [:2] do
            for timing in [:5] do
              for capped in [:2] do
                unless check status n hit mode mesh timing capped do
                  throw (IO.userError s!"failed case {cases}")
                cases := cases + 1
  unless cases == 8320 do throw (IO.userError "incomplete cases")
  IO.println s!"score-duplicate reference: {cases} cases passed"
