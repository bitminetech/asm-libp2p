import Reference.GSAnnounce

open Libp2p Libp2p.GSSendSub

private abbrev Log := List (Word × Word)
private def store (xs : Log) (a v : Word) := xs ++ [(a,v)]
private def byte (xs : Log) (a : Word) (v : Byte) := store xs a (v.zeroExtend 64)

private def encode (n : Nat) : List Byte :=
  if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 (128+n%128),BitVec.ofNat 8 (n/128)]

private def sample (n k gate chained bits : Nat) : Bool := Id.run do
  let name := (List.range n).map fun j => BitVec.ofNat 8 (j*137+gate)
  let sub := bits%2
  let want := sub == 1 && (bits/2)%2 == 1
  let send := sub == 1 && (bits/4)%2 == 1
  let payload := [8,BitVec.ofNat 8 sub,18] ++ encode n ++ name ++
    (if want then [24,1] else []) ++ (if send then [32,1] else [])
  let body := [10] ++ encode payload.length ++ payload
  let hdr := encode body.length ++ [10] ++ encode payload.length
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
  let q : Request := ⟨3584,name,sub == 1,word (0xff03 + 4*(bits/2)),heap,push⟩
  let count := (n+k+gate+chained+bits)%4
  let start := if count == 0 then 3072 else 3072 - (count-1)*184
  let rows := (List.range count).map fun i =>
    if i+1 == count then q else { q with push := {push with peer := start+ i*184, tag := 2*2^32+9} }
  let run (x : Request) := reference store byte (GSRpc.reference store byte id 0 70000 (rpc x))
    (GSPush.reference store id 0 70000 x.push) 0 70000 x
  let probe (x : Request) (m : Log) := store m 71048 (GSAnnounce.decision x)
  let log := GSAnnounce.reference store probe run 71000 (word start) rows []
  let mut preLog : Log := []
  for i in [:count] do
    let cur := start+ i*184
    let ready := i+1 == count && (gate == 0 || gate >= 4)
    preLog := preLog ++ [(71088,word cur),(71024,word (cur+184)),(71032,word (count - i - 1)),
      (71096,3584),(71104,word sub),(71112,if want then 1 else 0),(71120,if send then 1 else 0),
      (71048,if ready then 1 else 0)]
  if count == 0 || (gate > 0 && gate < 4) then return log == preLog
  let init : Log := preLog ++ [(70016,word payload.length),(70024,1),(70032,word body.length),(70008,word total)]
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
          for bits in [:8] do
            unless sample flag k gate tail bits do
              throw (IO.userError s!"announcement case {flag} {k} {gate} {tail} {bits} failed")
            count := count+1
  IO.println s!"PASS {count} announcement cases"
