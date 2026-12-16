import Reference.GSSendPrune

open Libp2p Libp2p.GSSendPrune

private abbrev Log := List (Word × Word)
private def store (xs : Log) (a v : Word) := xs ++ [(a,v)]
private def byte (xs : Log) (a : Word) (v : Byte) := store xs a (v.zeroExtend 64)

private def encode (n : Nat) : List Byte := Id.run do
  let mut v := n
  let mut xs := []
  for _ in [:10] do
    if v < 128 then return xs ++ [BitVec.ofNat 8 v]
    xs := xs ++ [BitVec.ofNat 8 (128 + v%128)]
    v := v / 128
  return xs

private def sample (n k gate chained : Nat) : Bool := Id.run do
  let name := (List.range n).map fun j => BitVec.ofNat 8 (j*137+gate)
  let seconds := ([0,1,60,127,128,129,16383,16384,2^32,2^32-1,2^63,2^64-1] : List Nat)[(k+gate+chained)%12]!
  let prune := [10] ++ encode n ++ name ++ [24] ++ encode seconds
  let payload := [34] ++ encode prune.length ++ prune
  let body := [26] ++ encode payload.length ++ payload
  let hdr := encode body.length ++ [26] ++ encode payload.length
  let total := hdr.length + payload.length
  let target := (39+total).log2 + 1
  let heap : GSAlloc.Request := ⟨4096,16,65536-(if k ≤ 16 then 2^k else 0),total,
    fun i => if i == k && k ≤ 16 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨4096,16,heap.used+2^target,some ⟨0,target⟩,
    fun x => if x == 0 then word target else if x < 2^k then word (2^32+x.log2) else 0,
    fun _ => none,fun _ => none,fun i => if i < k then some (2^ i) else none⟩
  let queued := if gate == 4 then 17 else if gate == 5 then 16 else 0
  let tail : Word := if chained == 1 && k < 16 then 36880 else -1
  let push : GSPush.Request := ⟨free,3072,word ((if gate == 1 then 2 else 1)*2^32+9),
    if gate == 2 then 1 else 3,if gate == 3 then -1 else 1,2048,word queued,16,tail,word total⟩
  let q : Request := ⟨3584,name,word seconds,heap,push⟩
  let log := reference store byte (GSRpc.reference store byte id 0 70000 (rpc q))
    (GSPush.reference store id 0 70000 push) 0 70000 q []
  let init : Log := [(70056,word prune.length),(70016,word payload.length),(70024,3),(70032,word body.length),(70008,word total)]
  if k < target || k > 16 then return log == init ++ [(70000,0),(70008,0)]
  let mut expected : Log := init ++ [(70000,4112),(word (1592+8*k),-1),(4112,-1),(4120,word total),(4128,0)]
  for i in [:k-target] do
    let j := k-1 - i
    let dest := 4096+2^j
    expected := expected ++ [(word (1592+8*j),word (2^j)),(word dest,word (2^32+j)),
      (word (dest+8),-1),(word (dest+16),-1)]
  expected := expected ++ [(4096,word target),(1976,word free.used)] ++
    (hdr.zipIdx.map fun (v,i) => (word (4136+ i),v.zeroExtend 64)) ++
    [(70008,word (4136+hdr.length))] ++
    (payload.zipIdx.map fun (v,i) => (word (4136+hdr.length+ i),v.zeroExtend 64)) ++ [(70008,3072)]
  if gate == 0 || gate == 5 then
    return log == expected ++ [(if tail == -1 then 2504 else tail,4112),(2512,4112),
      (2520,word (queued+total)),(70008,1)]
  expected := expected ++ [(70008,0),(1976,word heap.used)]
  for i in [target:k] do
    expected := expected ++ [(word (4096+2^ i),word i),(word (1592+8* i),-1)]
  return log == expected ++ [(4096,word (2^32+k)),(4104,-1),(4112,-1),(word (1592+8*k),0)]

def main : IO Unit := do
  let mut count := 0
  for flag in [0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256] do
    for k in [6:18] do
      for gate in [:6] do
        for tail in [:2] do
          unless sample flag k gate tail do
            throw (IO.userError s!"prune case {flag} {k} {gate} {tail} failed")
          count := count+1
  IO.println s!"PASS {count} prune cases"
