import Reference.ConnNew
open Libp2p
open Libp2p.HeapAlloc

private def oracle (q : Request) : List Edit := Id.run do
  let mut target := 6
  for j in [6:q.top+1] do
    if 2^j < q.bytes + 16 then target := j+1
  for k in [target:q.top+1] do
    if let some pos := q.first k then
      let mut ans : List Edit := [(none,word (q.start+pos+16)),(some (1592+8*k),link (q.next pos))]
      if let some y := q.next pos then ans := ans ++ [(some (q.start+y+16),-1)]
      for j in [:k-target] do
        let ord := k-1-j
        let upper := pos+2^ord
        let p := q.start+upper
        ans := ans ++ [(some (1592+8*ord),word upper),(some p,word (4294967296+ord)),
          (some (p+8),-1),(some (p+16),-1)]
      return ans ++ [(some (q.start+pos),word target),(some 1976,word (q.used+2^target))]
  return [(none,0)]

private abbrev Log := List (Word × Word)
private def store (m : Log) (a x : Word) := (a,x)::m

private def sample (vacancy mode seed flag : Nat) : Bool := Id.run do
  let top := if mode == 1 then 16 else 18
  let cap := 2^top
  let n := if vacancy == 4 then 0 else 3
  let gen := if seed == 2 then 4294967295 else seed*111
  let now : Word := if seed == 2 then -4 else word (seed*47)
  let flags := word flag
  let live := word (if vacancy < n then n-1 else n)
  let heads := (List.range n).map fun i => word (gen + if i == vacancy then 0 else 3*4294967296)
  let order := if mode == 5 then 18 else if mode == 1 then 16 else 17
  let pos := if mode == 3 then cap/2 else 0
  let used := if mode == 0 then cap else if mode == 4 then 0 else cap-2^order
  let heap : Request := ⟨7168,top,used,65552,
    fun k => if mode != 0 && k == order then some pos else none,
    fun x => if mode == 4 && x == 0 then some (cap/2) else none⟩
  let q : ConnNew.Request := ⟨⟨2048,209,heads⟩,heap,flags,now,31,live⟩
  let reserve := AllocSlot.reference store 0 8 q.table
  let run := HeapAlloc.expected store 0 16 heap
  let actual := ConnNew.reference store reserve run 0 8 q []
  if vacancy ≥ n then return actual == [(8,0)] && ConnNew.offset q == 0
  let row := word (2048+vacancy*1680)
  let generation := word ((gen+1)%4294967296)
  let mut want := [(row,generation+4294967296)]
  for i in [1:210] do want := store want (row+word (8*i)) 0
  want := store want 8 row
  if flag < 1024 then
    for edit in oracle heap do
      want := store want (edit.1.elim 16 word) edit.2
    if mode < 2 then
      want := store (store want row generation) 8 0
      return actual == want && ConnNew.offset q == 0
    want := store want (row+128) (word (7184+pos))
  want := store want (row+8) flags
  for i in [16,1520,1464,1544] do want := store want (row+word i) (-1)
  want := store (store want (row+64) (now+31)) 1584 (live+1)
  return actual == want && ConnNew.offset q == row

def main : IO Unit := do
  let mut count := 0
  for vacancy in [:5] do
    for mode in [:6] do
      for seed in [:3] do
        for flag in [0,1,1024,1025] do
          unless sample vacancy mode seed flag do
            throw (IO.userError s!"conn-new {vacancy} {mode} {seed} {flag}")
          count := count+1
  IO.println s!"conn-new: {count} cases passed"
