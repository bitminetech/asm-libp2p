import Reference.OnStreamWrite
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

private def sample (mode order size cap room seed : Nat) : Bool := Id.run do
  let generation := 0x80000007
  let handle := word ((generation + (if mode == 2 then 1 else 0))*2^32 + (if mode == 1 then 1 else 0))
  let flags : Word := (if mode == 5 then 0 else 128) ||| (if mode == 6 then 8 else 0) |||
    (if mode == 7 then 32 else 0) ||| (if mode == 8 then 0x201 else 0)
  let kind : Word := if mode == 4 then 2 else 3
  let row : OnStreamClose.Request := ⟨69632,⟨2048,1⟩,handle,fun i =>
    if i == 2048 then word (generation + (if mode == 3 then 0 else 2^32))
    else if i == 2072 then flags else if i == 2080 then kind else 0⟩
  let first := fun i => if i == order && i ≤ 16 then some 0 else none
  let used := if order ≤ 16 then 65536-2^order else 65536
  let heap : Request := ⟨4096,16,used,size,first,fun _ => none⟩
  let bytes := (List.range size).map fun i => BitVec.ofNat 8 (37*i+seed)
  let queue : StreamQueue.Request := ⟨heap,2048,none,0,bytes⟩
  let free : HeapFree.Request := ⟨4096,16,used,none,fun _ => 0,fun _ => none,fun _ => none,first⟩
  let abort : StreamAbort.Request := ⟨⟨free,[],2048,flags⟩,kind,3,handle,⟨40+room,24,16,0,4⟩⟩
  let q : OnStreamWrite.Request := ⟨row,queue,abort,cap⟩
  let runQueue := StreamQueue.reference store put 0 16 queue
  let runReset := StreamReset.reference store (fun m _ => m) 0 abort.reset []
  let runAbort := StreamAbort.reference store runReset 80000 abort
  let mut expected : Log := []
  let mut route := OnStreamWrite.Route.ignore
  if mode == 0 || mode == 8 then
    route := .queued
    if size > cap then route := .overflow
    else if size != 0 then
      let updates := oracle heap
      for (addr,value) in updates do
        expected := (word (addr.getD 16),value,8)::expected
      if let some (_,off) := updates.head? then
        if off == 0 then route := .exhausted
        else
          expected := (2152,word size,8)::(2144,off,8)::(2136,off,8)::expected
          for i in [:size] do
            expected := (off+word (24+i),word ((37*i+seed)%256),1)::expected
    if route == .overflow || route == .exhausted then
      if room ≥ 24 then
        expected := (80056,handle,8)::(80048,15,8)::(80040,24,8)::(80016,40,8)::expected
      expected := (2072,(flags ||| 32) &&& ~~~128,8)::(2152,0,8)::(2144,-1,8)::expected
  return OnStreamWrite.route q == route && OnStreamWrite.reference runQueue runAbort q [] == expected

def main : IO Unit := do
  let mut count := 0
  for m in [:9] do
    for n in [0,1,7,8,9,23,24,25,87,88,89,217] do
      for order in [6,16,17] do
        for room in [23,24,32] do
          for seed in [17,18] do
            for cap in [n-1,n,n+1] do
              unless sample m order n cap room seed do
                throw (IO.userError s!"on-stream-write {m} {order} {n} {cap} {room} {seed}")
              count := count+1
  IO.println s!"on-stream-write: {count} cases passed"
