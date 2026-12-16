import Reference.GossipOutReady

open Libp2p Libp2p.GSSendSub

private abbrev Log := List (Word × Word)
private def store (xs : Log) (a v : Word) := xs ++ [(a,v)]
private def byte (xs : Log) (a : Word) (v : Byte) := store xs a (v.zeroExtend 64)

private def encode (n : Nat) : List Byte :=
  if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 (128+n%128),BitVec.ofNat 8 (n/128)]

private def sample (n k gate chained bits : Nat) : Bool := Id.run do
  let name := (List.range n).map fun j => BitVec.ofNat 8 (j*137+gate)
  let mode := bits / 4
  let advertise := mode ≤ 1
  let ext := mode == 1
  let protocol := if mode ≤ 1 then 0 else mode - 1
  let mask : Word := if mode == 3 then 6 else 14
  let flags := word (0xff02 + (if ext then 0 else 1) + 4*(bits%4))
  let want := bits%2 == 1
  let send := (bits/2)%2 == 1
  let payload : List Byte := if ext then [50,2,80,1] else [8,1,18] ++ encode n ++ name ++
    (if want then [24,1] else []) ++ (if send then [32,1] else [])
  let field : Byte := if ext then 26 else 10
  let body := [field] ++ encode payload.length ++ payload
  let hdr := encode body.length ++ [field] ++ encode payload.length
  let total := hdr.length + payload.length
  let target := (39+total).log2 + 1
  let heap : GSAlloc.Request := ⟨4096,16,65536-(if k ≤ 16 then 2^k else 0),total,
    fun i => if i == k && k ≤ 16 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨4096,16,heap.used+2^target,some ⟨0,target⟩,
    fun x => if x == 0 then word target else if x < 2^k then word (2^32+x.log2) else 0,
    fun _ => none,fun _ => none,fun i => if i < k then some (2^ i) else none⟩
  let queued := if gate == 4 then 17 else if gate == 5 then 16 else 0
  let tail : Word := if chained == 1 && k < 16 then 36880 else -1
  let before : Word := if gate == 2 then 1 else 3
  let push : GSPush.Request := ⟨free,2840,word ((if gate == 1 then 2 else 1)*2^32+9),
    before ||| mask,if gate == 3 then -1 else 1,2048,word queued,16,tail,word total⟩
  let q : Request := ⟨3584,name,true,flags,heap,push⟩
  let count := (n+k+gate+chained+bits)%3
  let start := if count == 2 then 3128 else 3584
  let used := (gate+n+k)%4 != 0
  let rows : List GossipOutReady.Entry := (List.range count).map fun i =>
    if i+1 == count then ⟨used,q⟩ else ⟨false,{q with topic := 3128, flags := 13}⟩
  let ad : GSSendExt.Request := ⟨if mode == 0 then 0 else 1,heap,push⟩
  let request : GossipOutReady.Request := ⟨word start,2840,before,protocol,true,true,ad,69632,rows⟩
  let run (e : GossipOutReady.Entry) :=
    reference store byte (GSRpc.reference store byte id 0 71048 (rpc e.sub))
      (GSPush.reference store id 0 71048 e.sub.push) 0 71048 e.sub
  let offer := GSSendExt.reference store byte (GSRpc.reference store byte id 0 71048 (GSSendExt.rpc ad))
    (GSPush.reference store id 0 71048 push) 0 71048 ad
  let log := GossipOutReady.reference store offer run 0 71000 request []
  if GossipOutReady.advertise request != (if advertise then 1 else 0) then return false
  let pre : Log := [(71088,2840),(2912,before ||| mask)]
  let mut slots : Log := []
  for i in [:count] do
    let cur := start+ i*456
    slots := slots ++ [(71096,word cur),(71024,word (cur+456)),(71032,word (count - i - 1)),
      (71088,2840),(71104,1),(71112,if i+1 < count || want then 1 else 0),
      (71120,if i+1 < count || send then 1 else 0)]
  if !ext && (count == 0 || !used) then return log == pre ++ slots
  let endLog : Log := if ext then slots else []
  let init : Log := pre ++ (if ext then [] else slots) ++
    [(71064,word payload.length),(71072,if ext then 3 else 1),(71080,word body.length),(71056,word total)]
  if k < target || k > 16 then return log == init ++ [(71048,0),(71056,0)] ++ endLog
  let mut expected : Log := init ++ [(71048,4112),(word (1592+8*k),-1),(4112,-1),(4120,word total),(4128,0)]
  for i in [:k-target] do
    let j := k-1 - i
    let dest := 4096+2^j
    expected := expected ++ [(word (1592+8*j),word (2^j)),(word dest,word (2^32+j)),
      (word (dest+8),-1),(word (dest+16),-1)]
  expected := expected ++ [(4096,word target),(1976,word free.used)] ++
    (hdr.zipIdx.map fun (v,i) => (word (4136+ i),v.zeroExtend 64)) ++
    [(71056,word (4136+hdr.length))] ++
    (payload.zipIdx.map fun (v,i) => (word (4136+hdr.length+ i),v.zeroExtend 64)) ++ [(71056,2840)]
  if gate == 0 || gate == 2 || gate == 5 then
    return log == expected ++ [(if tail == -1 then 2504 else tail,4112),(2512,4112),
      (2520,word (queued+total)),(71056,1)] ++ endLog
  expected := expected ++ [(71056,0),(1976,word heap.used)]
  for i in [target:k] do
    expected := expected ++ [(word (4096+2^ i),word i),(word (1592+8* i),-1)]
  return log == expected ++ [(4096,word (2^32+k)),(4104,-1),(4112,-1),(word (1592+8*k),0)] ++ endLog

def main : IO Unit := do
  let mut count := 0
  for flag in [0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256] do
    for k in [6:18] do
      for gate in [:6] do
        for tail in [:2] do
          for bits in [:16] do
            unless sample flag k gate tail bits do
              throw (IO.userError s!"outbound readiness case {flag} {k} {gate} {tail} {bits} failed")
            count := count+1
  IO.println s!"PASS {count} outbound readiness cases"
