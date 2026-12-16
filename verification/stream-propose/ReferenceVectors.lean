import Reference.StreamPropose
open Libp2p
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

private abbrev Log := List (Word × Word × Nat)
private def store (m : Log) (a x : Word) := (a,x,8)::m
private def put (m : Log) (a : Word) (x : BitVec 8) := (a,x.setWidth 64,1)::m

def main : IO Unit := do
  let mut count := 0
  for top in [16,24] do
    for k in [6:top+2] do
      for mode in [:3] do
        for test in [0,1,7,8,21,22,23,24,86,87,126,127,128,129,130,131,132,133,134,135,136,137] do
          let gs := test > 128
          let flags := (test-129)/3
          let idx := test%3
          let v := 1+(flags-idx)
          let n := if gs then 14 else test
          let pos := if k+1 < top && mode == 1 then 2^k else 0
          let first := fun i => if i == k && i < top then some pos else none
          let bytes := if gs then (s!"/meshsub/1.{v}.0".toUTF8.data.toList.map UInt8.toBitVec) else
            (List.range n).map fun i => BitVec.ofNat 8 (37*i+17)
          let head := if n+1 < 128 then [BitVec.ofNat 8 (n+1)] else [BitVec.ofNat 8 (n+1),1]
          let frame := head ++ bytes ++ [10]
          let size := frame.length
          let heap : Request := ⟨4096,top,0,size,first,fun _ => none⟩
          let tail := if mode == 2 && k < top then some (4096+2^(top-1)+16) else none
          let pending := if tail.isSome then 9 else 0
          let q : StreamPropose.Request := ⟨heap,2048,tail,pending,if gs then 0 else 4096+2^top-1024,idx,
            if flags > 0 then 1 else 0,if flags > 1 then 1 else 0,bytes⟩
          let mut expected : Log := []
          let mut status : Word := 0
          if size != 0 then
            let updates := oracle heap
            for (addr,value) in updates do
              expected := (word (addr.getD 16),value,8)::expected
            if let some (_,off) := updates.head? then
              if off == 0 then status := 1
              else
                expected := (word (tail.getD 2136),off,8)::expected
                expected := (2144,off,8)::expected
                expected := (2152,word (pending+size),8)::expected
                for i in [:size] do
                  expected := (off+word (24+i),(frame[i]!).setWidth 64,1)::expected
          unless (if gs then q.gossip.frame else q.app.frame) == frame && StreamPropose.status q == status &&
              StreamPropose.reference store put 0 16 q [] == expected do
            throw (IO.userError s!"stream-propose {top} {k} {mode} {size}")
          count := count+1
  IO.println s!"PASS {count} stream-propose cases"
