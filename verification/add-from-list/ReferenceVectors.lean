import Reference.AddFromList

open Libp2p Libp2p.GSSendGraft

private abbrev Log := List (Word × Word)
private def store (xs : Log) (a v : Word) := xs ++ [(a,v)]
private def byte (xs : Log) (a : Word) (v : Byte) := store xs a (v.zeroExtend 64)

private def encode (n : Nat) : List Byte :=
  if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 (128+n%128),BitVec.ofNat 8 (n/128)]

private def sample (n k gate chained count : Nat) : Bool := Id.run do
  let name := (List.range n).map fun j => BitVec.ofNat 8 (j*137+gate)
  let graft := [10] ++ encode n ++ name
  let payload := [26] ++ encode graft.length ++ graft
  let body := [26] ++ encode payload.length ++ payload
  let hdr := encode body.length ++ [26] ++ encode payload.length
  let total := hdr.length + payload.length
  let target := (39+total).log2 + 1
  let heap : GSAlloc.Request := ⟨8192,16,65536-(if k ≤ 16 then 2^k else 0),total,
    fun i => if i == k && k ≤ 16 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨8192,16,heap.used+2^target,some ⟨0,target⟩,
    fun x => if x == 0 then word target else if x < 2^k then word (2^32+x.log2) else 0,
    fun _ => none,fun _ => none,fun i => if i < k then some (2^ i) else none⟩
  let queued := if gate == 4 then 17 else if gate == 5 then 16 else 0
  let tail : Word := if chained == 1 && k < 16 then 40976 else -1
  let pi := (n+gate)%4
  let ti := (k+chained)%4
  let topic := 4096 + ti * 456
  let flags : Word := if gate%2 == 1 then -3 else 0
  let now : Word := if chained == 1 then -1 - word n else word n
  let mesh := (gate + k)%(5-count)
  let rows : List MeshAdd.Request := (List.range count).map fun i =>
    let id := (pi + count - 1 - i)%4
    let handle := if i+1 < count || gate == 1 then 2 else 1
    let push : GSPush.Request := ⟨free,3072+ id*184,word (handle*2^32+9),
      if gate == 2 then 1 else 3,if gate == 3 then -1 else 1,2048,word queued,16,tail,word total⟩
    ⟨⟨word topic,name,heap,push⟩,4,4,3072,4096,6144,id,ti,now,flags,word (mesh+ i)⟩
  let submit := fun request => MeshAdd.reference store (fun r => reference store byte
    (GSRpc.reference store byte id 0 80000 (rpc r))
    (GSPush.reference store id 0 80000 r.push) 0 80000 r) 0 80000 request
  let log := AddFromList.reference store submit 79952 90000 rows []
  let mut output : Log := []
  for i in [:count] do
    let id := (pi + count - 1 - i)%4
    let peer := 3072 + id*184
    let cell := 6144 + (id * 4 + ti) * 64
    output := output ++ [(79976,word (90004+4* i)),(79984,word (count-1- i)),(80000,word id),
      (80008,word ti),(80016,now)]
    let init : Log := [(word cell,flags ||| 2),(word (cell+8),now),(word (topic+288),word (mesh+ i+1)),
      (80040,word peer),(80048,word topic),(80056,word graft.length),(80016,word payload.length),(80024,3),(80032,word body.length),(80008,word total)]
    if k < target || k > 16 then
      output := output ++ init ++ [(80000,0),(80008,0)]
      continue
    let mut expected : Log := init ++ [(80000,8208),(word (1592+8*k),-1),(8208,-1),(8216,word total),(8224,0)]
    for i in [:k-target] do
      let j := k-1 - i
      let dest := 8192+2^j
      expected := expected ++ [(word (1592+8*j),word (2^j)),(word dest,word (2^32+j)),
        (word (dest+8),-1),(word (dest+16),-1)]
    expected := expected ++ [(8192,word target),(1976,word free.used)] ++
      (hdr.zipIdx.map fun (v,i) => (word (8232+ i),v.zeroExtend 64)) ++
      [(80008,word (8232+hdr.length))] ++
      (payload.zipIdx.map fun (v,i) => (word (8232+hdr.length+ i),v.zeroExtend 64)) ++ [(80008,word peer)]
    if i+1 == count && (gate == 0 || gate == 5) then
      output := output ++ expected ++ [(if tail == -1 then 2504 else tail,8208),(2512,8208),
        (2520,word (queued+total)),(80008,1)]
      continue
    expected := expected ++ [(80008,0),(1976,word heap.used)]
    for i in [target:k] do
      expected := expected ++ [(word (8192+2^ i),word i),(word (1592+8* i),-1)]
    output := output ++ expected ++ [(8192,word (2^32+k)),(8200,-1),(8208,-1),(word (1592+8*k),0)]

  return log == output

def main : IO Unit := do
  let mut count := 0
  for flag in [0,1,16,17,18,80,81,82,120,121,122,123,124,125,126,127,128,129,200,201,202,255,256] do
    for k in [6:18] do
      for gate in [:6] do
        for tail in [:2] do
          for length in [:5] do
            unless sample flag k gate tail length do
              throw (IO.userError s!"mesh list case {flag} {k} {gate} {tail} {length} failed")
            count := count+1
  IO.println s!"PASS {count} mesh list cases"
