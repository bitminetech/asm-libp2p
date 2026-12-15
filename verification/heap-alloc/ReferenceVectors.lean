import Reference.HeapAlloc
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

def main : IO Unit := do
  let mut count := 0
  for top in [16,17,24,32,40] do
    for k in [6:top+2] do
      for mode in [:3] do
        for j in [6:top+1] do
          for size in [0,2^j-17,2^j-16,2^j-15,2^64-1] do
            let pos := if k < top && mode == 1 then 2^k else 0
            let first := fun i => if i == k && i ≤ top then some pos else none
            let next := fun _ => if mode == 2 && k < top then some (2^k) else none
            let q : Request := ⟨1992+8*mode,top,0,size,first,next⟩
            unless reference q == oracle q do
              throw (IO.userError s!"heap-alloc {top} {k} {mode} {size}")
            count := count+1
  IO.println s!"PASS {count} heap-alloc cases"
