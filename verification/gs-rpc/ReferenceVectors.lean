import Reference.GSRpc
open Libp2p.GSAlloc

private def oracle (q : Request) : List Edit := Id.run do
  let mut target := 6
  for j in [6:q.top+1] do
    if 2^j < q.bytes + 40 then target := j+1
  for k in [target:q.top+1] do
    if let some pos := q.first k then
      let mut ans : List Edit := [(none,word (q.start+pos+16)),(some (1592+8*k),link (q.next pos))]
      if let some y := q.next pos then ans := ans ++ [(some (q.start+y+16),-1)]
      ans := ans ++ [(some (q.start+pos+16),-1),(some (q.start+pos+24),word q.bytes),
        (some (q.start+pos+32),0)]
      for j in [:k-target] do
        let ord := k-1-j
        let upper := pos+2^ord
        let p := q.start+upper
        ans := ans ++ [(some (1592+8*ord),word upper),(some p,word (4294967296+ord)),
          (some (p+8),-1),(some (p+16),-1)]
      return ans ++ [(some (q.start+pos),word target),(some 1976,word (q.used+2^target))]
  return [(none,0)]

open Libp2p

private def digits (n : Nat) : List (BitVec 8) := Id.run do
  let mut rest := n
  let mut xs := []
  for _ in [:10] do
    let v := rest % 128
    rest := rest / 128
    xs := xs ++ [BitVec.ofNat 8 (v + (if rest = 0 then 0 else 128))]
    if rest = 0 then return xs
  return xs

def main : IO Unit := do
  let mut count := 0
  for top in [16,17] do
    for k in [6:top+2] do
      for mode in [:3] do
        for n in [0,1,4,20,21,22,125,126,127,128,16380,16381,16383,16384,
                  65489,65490,65491,2^32,2^64-22] do
          for field in [1,2,3,10] do
            let pos := if k < top && mode == 1 then 2^(top-1) else 0
            let first := fun i => if i == k && i ≤ top then some pos else none
            let next := fun _ => if mode == 2 && k < top then some (2^(top-1)) else none
            let free := if k > top then 0 else if mode == 2 && k < top then 2^(k+1) else 2^k
            let inner := BitVec.ofNat 8 (8*field+2) :: digits n
            let size := inner.length+n
            let wire := digits size ++ inner
            let heap : Request := ⟨1992+8*mode,top,2^top-free,wire.length+n,first,next⟩
            let q : GSRpc.Request := ⟨heap,word n,word field⟩
            let expected := oracle heap
            let chunk := (expected.head?.map Prod.snd).getD 0
            let place := if chunk = 0 then 0 else chunk+word (24+wire.length)
            unless reference heap == expected && GSRpc.total q == heap.bytes &&
                GSRpc.body q == word size && GSRpc.header q == wire && GSRpc.chunk q == chunk &&
                GSRpc.place q == place do
              throw (IO.userError s!"gs-rpc {top} {k} {mode} {n} {field}")
            count := count+1
  IO.println s!"PASS {count} gs-rpc cases"
