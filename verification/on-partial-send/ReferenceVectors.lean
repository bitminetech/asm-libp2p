import Reference.OnPartialSend

open Libp2p Libp2p.OnPartialSend

private def encode (n : Nat) : Bytes :=
  if n < 128 then [BitVec.ofNat 8 n] else [BitVec.ofNat 8 (128+n%128),BitVec.ofNat 8 (n/128)]

def check (mode gate k mask len : Nat) (size : len ≤ 256) : Bool := Id.run do
  let name := (List.range 256).map fun i => UInt8.ofNat (i*137+gate)
  let data := ByteArray.mk name.toArray
  have fits : len ≤ data.size := by simpa [data,name,ByteArray.size] using size
  let digest := Hash.digest (name.take len)
  let tag := if mode == 2 then digest ^^^ 1 else digest
  let key : TopicFind.Request := ⟨69632,3264,[⟨true,tag,data,len,fits⟩],data,len,fits⟩
  let handle := word ((if mode == 5 then 8 else 9)*2^32 + if mode == 6 then 1 else 0)
  let header := word ((if gate == 1 then 2 else 1)*2^32+9)
  let flags : Word := (if gate == 2 then 1 else 3) + (if mode == 4 then 0 else 64)
  let groupLen := if (mask/2)%2 == 1 then 128 else 0
  let metaSize := if mask%2 == 1 then 127 else 0
  let msgLen := if mask >= 4 then 1024 else 0
  let group := (List.range groupLen).map fun j => BitVec.ofNat 8 (j*37+k)
  let metadata := (List.range metaSize).map fun j => BitVec.ofNat 8 (j*79+len)
  let content := (List.range msgLen).map fun j => BitVec.ofNat 8 (j*41+len)
  let full := mode == 0 && msgLen != 0
  let payload := [10] ++ encode len ++ (name.take len).map UInt8.toBitVec ++ [18] ++ encode groupLen ++ group ++
    (if full then [26] ++ encode msgLen ++ content else []) ++
    (if metaSize == 0 then [] else [34] ++ encode metaSize ++ metadata)
  let body := 1 + (encode payload.length).length + payload.length
  let total := (encode body).length + body
  let target := (39+total).log2 + 1
  let heap : GSAlloc.Request := ⟨4096,16,65536-(if k ≤ 16 then 2^k else 0),total,
    fun i => if i == k && k ≤ 16 then some 0 else none,fun _ => none⟩
  let free : HeapFree.Request := ⟨4096,16,heap.used+2^target,some ⟨0,target⟩,
    fun x => if x == 0 then word target else if x < 2^k then word (2^32+x.log2) else 0,
    fun _ => none,fun _ => none,fun i => if i < k then some (2^ i) else none⟩
  let queued := if gate == 4 then 17 else if gate == 5 then 16 else 0
  let tail : Word := if groupLen != 0 && k < 16 then 36880 else -1
  let push : GSPush.Request := ⟨free,3072,header,flags,if gate == 3 then -1 else 1,
    2048,word queued,16,tail,word total⟩
  let q : Request := ⟨⟨3072,1⟩,fun _ => header,handle,key,if mode == 3 then 0 else 1,flags,
    3744,if mode == 1 then 1 else 9,group,metadata,content,1600,heap,fun _ => push⟩
  let expected := mode < 3 && gate != 1 && (full || metaSize != 0)
  let groupStart := 56 + (len+7)/8*8
  let metaStart := groupStart + groupLen
  let offsets := [56,word groupStart] ++
    (if full then [word (metaStart+(metaSize+7)/8*8)] else []) ++ (if metaSize == 0 then [] else [word metaStart])
  return reference (!expected) (fun f req => expected && f == full &&
    req.parts.map (·.offset) == offsets && GSSendPartial.payload req == payload && req.push.peer == 3072) q

def main : IO Unit := do
  let mut count := 0
  for n in [1,127,128,256] do
    for mode in [:7] do
      for gate in [:6] do
        for k in [6,15,17] do
          for mask in [:8] do
            if h : n ≤ 256 then
              unless check mode gate k mask n h do
                throw (IO.userError s!"failed case {count}")
              count := count+1
  unless count == 4032 do throw (IO.userError "incomplete cases")
  IO.println s!"on-partial-send reference: {count} cases passed"
