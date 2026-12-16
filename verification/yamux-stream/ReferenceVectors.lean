import Reference.YamuxStream

open Libp2p.YamuxStream

private abbrev Log := List (Word × Nat × Word)
private def store (m : Log) (a x : Word) := (a,8,x)::m
private def small (m : Log) (a : Word) (x : BitVec 32) := (a,4,x.setWidth 64)::m

private def sample (mode side id dial backlog resets : Nat) : Bool := Id.run do
  let n := if mode == 6 then 257 else 4
  let count := if mode == 6 then 256 else if mode == 5 then 4 else if mode == 0 then 0 else 2
  let head : Word := if count == 0 then -1 else 0
  let headers := (List.range n).map fun i => word (4294967295 + if i < count then 3*4294967296 else 0)
  let chain := (List.range count).map fun i =>
    let hit := (i == 0 && (mode == 2 || mode == 3)) || (i == 1 && (mode == 1 || mode == 3))
    Libp2p.MuxFind.Entry.mk i (word (if hit then id else 22+i)) (word (8+i%2))
  let q : Request := ⟨⟨⟨7168,45,headers⟩,101744,2048,dial,word count,152,head,word id,0⟩,
    chain,word side,word (128+dial),word backlog,word resets⟩
  let actual := reference store small 0 8 q []
  let c := word (2048+1680*dial)
  if side == 1 then
    let result : Word := if mode == 1 || mode == 3 then 7536 else if mode == 2 then 7168 else 0
    return answer q == result && actual == [(8,8,result)]
  if id%2 == dial || mode == 2 || mode == 3 then
    return answer q == -1 && actual == [(8,8,-1)]
  if backlog == 256 || mode == 5 || mode == 6 then
    let writes := if resets < 6 then
      [(c+1632,8,word (resets+1)),(c+word (1640+4*resets),4,word id),(8,8,0)]
      else [(8,8,0)]
    return answer q == 0 && actual == writes
  let row := word (7168+count*368)
  let mut want := [(row,8,4294967296)]
  for i in [1:46] do want := store want (row+word (8*i)) 0
  want := store want 8 row
  for (i,value) in [(8,word dial),(16,word id),(24,0),(56,152),(64,262144),
      (72,262144),(88,-1),(96,-1),(120,-1),(112,head)] do
    want := store want (row+word i) value
  want := store want (c+1520) (word count)
  want := store want (c+1528) (word (count+1))
  if count != 0 then want := store want (7168+120) (word count)
  want := store want (row+24) 4
  want := store want (c+1536) (word (backlog+1))
  return answer q == row && actual == want

def main : IO Unit := do
  let mut total := 0
  for mode in [:7] do
    for side in [:2] do
      for id in [1,2,4294967295] do
        for dial in [:2] do
          for backlog in [0,255,256] do
            for resets in [0,5,6] do
              unless sample mode side id dial backlog resets do
                throw (IO.userError s!"yamux-stream {mode} {side} {id} {dial} {backlog} {resets}")
              total := total+1
  IO.println s!"yamux-stream: {total} cases passed"
