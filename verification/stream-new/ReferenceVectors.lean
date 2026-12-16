import Reference.StreamNew

open Libp2p.StreamNew

private abbrev Log := List (Word × Word)
private def store (m : Log) (a x : Word) := (a,x)::m

private def sample (v count seed owner localBit : Nat) : Bool := Id.run do
  let n := if v == 4 && count == 0 then 0 else count+4
  let gap := if v == 0 then 0 else if v == 1 then n/2 else if v == 2 then n-1 else if v == 4 && n != 0 then 1 else n
  let gen := if seed == 2 then 4294967295 else seed*111
  let peer : Word := if owner == 2 then -1 else word (37*owner)
  let id : Word := if seed == 2 then -1 else word (seed*123)
  let head : Word := if count == 0 then -1 else if gap == 0 then 1 else 0
  let heads := (List.range n).map fun i => word (gen + if i == gap || (v == 4 && i+1 == n) then 0 else 3*4294967296)
  let q : Request := ⟨⟨7168,45,heads⟩,102848,2048,owner,word count,peer,head,id,word localBit⟩
  let actual := reference store 0 8 q []
  if count == 256 || gap ≥ n then return actual == [(8,0)] && slot q == 0
  let row := word (7168+gap*368)
  let c := word (2048+owner*1680)
  let mut want := [(row,word ((gen+1)%4294967296)+4294967296)]
  for i in [1:46] do want := store want (row+word (8*i)) 0
  want := store want 8 row
  for (i,value) in [(8,word owner),(16,id),(24,word localBit),(56,peer),(64,262144),
      (72,262144),(88,-1),(96,-1),(120,-1),(112,head)] do
    want := store want (row+word i) value
  want := store want (c+1520) (word gap)
  want := store want (c+1528) (word (count+1))
  if count != 0 then want := store want (7168+head*368+120) (word gap)
  return actual == want && slot q == row

def main : IO Unit := do
  let mut total := 0
  for v in [:5] do
    for n in [0,1,255,256] do
      for seed in [:3] do
        for owner in [:3] do
          for flag in [:2] do
            unless sample v n seed owner flag do
              throw (IO.userError s!"stream-new {v} {n} {seed} {owner} {flag}")
            total := total+1
  IO.println s!"stream-new: {total} cases passed"
