import Reference.ChunkTake

open Libp2p.ChunkTake

private def sample (len sent lim shift mode : Nat) : Bool := Id.run do
  let merge := mode == 2
  let used := if merge then 32768 else 65536
  let heap : Libp2p.HeapFree.Request := ⟨4096,16,used,some ⟨0,15⟩,
    fun x => if merge && x == 32768 then word (2^32+15) else 15,
    fun _ => none,fun _ => none,fun j => if merge && j == 15 then some 32768 else none⟩
  let next : Word := if mode == 1 then 36880 else -1
  let queued := len-sent + if mode == 1 then 17 else 0
  let q : Request := ⟨heap,2048,word len,word sent,word queued,next,word lim,shift⟩
  let read := fun a : Word => BitVec.ofNat 8 (37*(a.toNat-4136)+9)
  let edits : List (Word × Word) := reference read (fun xs a b => (a,b.setWidth 64)::xs)
    (fun xs a v => (a,v)::xs) id 0 70000 70144 q []
  let n := min (len-sent) lim
  let bytes := (List.range n).map fun j =>
    (word (70144+shift+j),word ((37*(sent+j)+9)%256))
  let partialEdits := bytes ++ [(70008,word n),(4128,word (sent+n)),(2152,word (queued-n))]
  if sent+n < len then return edits.reverse == partialEdits
  let pop := if mode == 1 then [(2136,next)] else [(2136,next),(2144,next)]
  let k := if merge then 16 else 15
  let repairs : List (Word × Word) := if merge then [(36864,15),(1712,-1)] else []
  return edits.reverse == partialEdits ++ pop ++ [(1976,word (used-32768))] ++ repairs ++
    [(4096,word (2^32+k)),(4104,-1),(4112,-1),(word (1592+8*k),0)]

def main : IO Unit := do
  let mut cases := 0
  for len in [0,1,7,8,9,63,257,32728] do
    for sent in [0,len/2,len-1,len] do
      for lim in [0,1,8,len-sent,len+1,2^64-1] do
        for shift in [:8] do
          for mode in [:3] do
            unless sample len sent lim shift mode do
              throw (IO.userError s!"unexpected chunk result {len} {sent} {lim} {shift} {mode}")
            cases := cases+1
  IO.println s!"PASS {cases} chunk delivery cases"
