import Reference.McPut

open Libp2p.McPut

private def pack (bs : List UInt8) (k : Nat) : Word :=
  word (((bs.drop k).take 8).foldr (fun b a => b.toNat + 256*a) 0)

private def entry (i : Nat) (b : UInt8) : Libp2p.IdxDel.Entry :=
  ⟨i,⟨(b :: List.replicate 31 0).toArray⟩,1,(by decide : 1 ≤ 32)⟩

private def store (m : Array Word) (a v : Word) : Array Word := m.set! (a.toNat/4) v

private def sample (n head used len : Nat) (keys : Array UInt8) : Bool := Id.run do
  let bs := (List.range len).map fun i => UInt8.ofNat (255 + 256*3 - 19*i)
  let slots := 2*n
  let start := 2048
  let tx := if len == 32 && head == 0 && used == n then 2048 else 1+(head+len)%5
  let width := 80+8*tx
  let index := start + width*n
  let heap := index + 4*slots
  let release := used == n && len%3 != 0
  let merge := release && len%3 == 2
  let alloc : Libp2p.HeapFree.Request := ⟨heap,16,if merge then 65472 else 65536,
    if release then some ⟨0,6⟩ else none,fun i => if merge && i == 64 then 0x100000006 else 6,
    fun _ => none,fun _ => none,fun i => if merge && i == 6 then some 64 else none⟩
  let home := (Libp2p.Hash.digest bs).toNat % slots
  let old := (head+n-used)%n
  let rows := (List.range used).map fun i => entry ((old+i)%n) keys[i]!
  let del : Libp2p.IdxDel.Request := ⟨slots,width,entry head keys[0]!,rows⟩
  let count := min (used+1) n
  let cells : Libp2p.IdxAdd.Cells := fun i =>
    let j := (i+slots-home)%slots
    if j < count-1 then BitVec.ofNat 32 ((head+1+n-count+j)%n+1) else 0
  let q : Request := ⟨heap+65536,start,n,index,head,used,len,pack bs 0,pack bs 8,
    pack bs 16,pack bs 24,word (2^32-1-used),word (heap+272),word len,word (2^64-1-len),tx,alloc,del,cells⟩
  let mut m := Array.replicate (heap/4+32) (17#64)
  m := m.set! (1552/4) (word used)
  for j in [:slots] do
    m := m.set! (index/4+(home+j)%slots) (if j < used then word ((old+j)%n+1) else 0)
  let actual := reference (fun m a v => store m a (v.setWidth 64)) store id id id id 0 q m
  let mut expected := m
  expected := (expected.set! (1544/4) (word ((head+1)%n))).set! (1552/4) (word count)
  for j in [:slots] do
    let v := if j < count then word ((head+1+n-count+j)%n+1) else 0
    expected := expected.set! (index/4+(home+j)%slots) v
  let row := #[word len,q.id0,q.id1,q.id2,q.id3,q.topic,q.payload,q.dataLength,q.window,1]
  for j in [:10+tx] do
    expected := expected.set! ((start+width*head)/4+2*j) (row[j]?.getD 0)
  if release then
    let level := if merge then 7 else 6
    expected := expected.set! (1976/4) (word (alloc.used-64))
    expected := expected.set! (heap/4) (word (2^32+level))
    expected := (expected.set! (heap/4+2) (-1)).set! (heap/4+4) (-1)
    if merge then
      expected := (expected.set! ((1592+8*6)/4) (-1)).set! (heap/4+16) 6
    expected := expected.set! ((1592+8*level)/4) 0
  return actual == expected

def main : IO Unit := do
  let mut cases := 0
  for n in [1:9] do
    for len in [1:33] do
      let bs := (List.range len).map fun i => UInt8.ofNat (255 + 256*3 - 19*i)
      let home := (Libp2p.Hash.digest bs).toNat % (2*n)
      let keys := ((List.range 255).map UInt8.ofNat).filter fun b =>
        (Libp2p.Hash.digest [b]).toNat % (2*n) == home
      unless keys.length ≥ n do throw <| IO.userError "insufficient colliding keys"
      for head in [:n] do
        for used in [:n+1] do
          unless sample n head used len keys.toArray do
            throw <| IO.userError s!"McPut mismatch {n} {head} {used} {len}"
          cases := cases + 1
  IO.println s!"McPut Lean reference passed {cases} cases"
