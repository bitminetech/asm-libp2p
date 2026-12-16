import Reference.GSSendExt

open Libp2p Libp2p.GSSendExt

private abbrev Log := List (Word × Word)
private def store (xs : Log) (a v : Word) := xs ++ [(a,v)]
private def byte (xs : Log) (a : Word) (v : Byte) := store xs a (v.zeroExtend 64)

private def sample (enabled k gate chained : Nat) : Bool := Id.run do
  let heap : GSAlloc.Request := ⟨4096,16,65536-(if k ≤ 16 then 2^k else 0),7,
    fun i => if i == k && k ≤ 16 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨4096,16,heap.used+64,some ⟨0,6⟩,
    fun x => if x == 0 then 6 else if x < 2^k then word (2^32+x.log2) else 0,
    fun _ => none,fun _ => none,fun i => if i < k then some (2^ i) else none⟩
  let queued := if gate == 4 then 17 else if gate == 5 then 16 else 0
  let tail : Word := if chained == 1 && k < 16 then 36880 else -1
  let push : GSPush.Request := ⟨free,3072,word ((if gate == 1 then 2 else 1)*2^32+9),
    if gate == 2 then 1 else 3,if gate == 3 then -1 else 1,2048,word queued,16,tail,7⟩
  let q : Request := ⟨word enabled,heap,push⟩
  let log := reference store byte (GSRpc.reference store byte id 0 70000 (rpc q))
    (GSPush.reference store id 0 70000 push) 0 70000 q []
  if enabled == 0 then return log.isEmpty
  let init : Log := [(70016,4),(70024,3),(70032,6),(70008,7)]
  if k > 16 then return log == init ++ [(70000,0),(70008,0)]
  let mut expected : Log := init ++ [(70000,4112),(word (1592+8*k),-1),(4112,-1),(4120,7),(4128,0)]
  for i in [:k-6] do
    let j := k-1 - i
    let dest := 4096+2^j
    expected := expected ++ [(word (1592+8*j),word (2^j)),(word dest,word (2^32+j)),
      (word (dest+8),-1),(word (dest+16),-1)]
  expected := expected ++ [(4096,6),(1976,word free.used),(4136,6),(4137,26),(4138,4),
    (70008,4139),(4139,50),(4140,2),(4141,80),(4142,1),(70008,3072)]
  if gate == 0 || gate == 5 then
    return log == expected ++ [(if tail == -1 then 2504 else tail,4112),(2512,4112),
      (2520,word (queued+7)),(70008,1)]
  expected := expected ++ [(70008,0),(1976,word heap.used)]
  for i in [6:k] do
    expected := expected ++ [(word (4096+2^ i),word i),(word (1592+8* i),-1)]
  return log == expected ++ [(4096,word (2^32+k)),(4104,-1),(4112,-1),(word (1592+8*k),0)]

def main : IO Unit := do
  let mut count := 0
  for flag in [0,1,2,2^64-1] do
    for k in [6:18] do
      for gate in [:6] do
        for tail in [:2] do
          unless sample flag k gate tail do
            throw (IO.userError s!"extension case {flag} {k} {gate} {tail} failed")
          count := count+1
  IO.println s!"PASS {count} extension cases"
