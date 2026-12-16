import Reference.GSPush

open Libp2p.GSPush

private def sample (st flags route backlog length mode : Nat) : Bool := Id.run do
  let merge := mode == 2
  let used := if merge then 32768 else 65536
  let heap : Libp2p.HeapFree.Request := ⟨4096,16,used,some ⟨0,15⟩,
    fun x => if merge && x == 32768 then word (2^32+15) else 15,
    fun _ => none,fun _ => none,fun j => if merge && j == 15 then some 32768 else none⟩
  let q : Request := ⟨heap,3072,word (2^32*st+4294967295),word flags,
    if route == 2 then -1 else word route,2048,word backlog,16,
    if mode == 1 then 36880 else -1,word length⟩
  let writes : List (Word × Word) := reference (fun xs a v => xs ++ [(a,v)]) id 0 70000 q []
  if st == 1 && flags % 4 ≥ 2 && route < 2 && backlog ≤ 16 then
    let s := 2048 + 368*route
    let dest := if mode == 1 then 36880 else s+88
    return writes == [(word dest,4112),(word (s+96),4112),(word (s+104),word (backlog+length)),(70008,1)]
  let k := if merge then 16 else 15
  let repairs : List (Word × Word) := if merge then [(36864,15),(1712,-1)] else []
  return writes == [(70008,0),(1976,word (used-32768))] ++ repairs ++
    [(4096,word (2^32+k)),(4104,-1),(4112,-1),(word (1592+8*k),0)]

def main : IO Unit := do
  let mut count := 0
  for st in [0,1,2,4294967295] do
    for flags in [0,1,2,3,2^64-1] do
      for route in [:3] do
        for backlog in [0,15,16,17,2^64-1] do
          for length in [0,1,32728] do
            for mode in [:3] do
              unless sample st flags route backlog length mode do
                throw (IO.userError s!"unexpected gossip result {st} {flags} {route} {backlog} {length} {mode}")
              count := count+1
  IO.println s!"PASS {count} gossip queue cases"
