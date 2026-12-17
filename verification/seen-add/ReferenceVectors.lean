import Reference.SeenAdd

open Libp2p.SeenAdd

private def pack (bs : List UInt8) (k : Nat) : Word :=
  word (((bs.drop k).take 8).foldr (fun b a => b.toNat + 256*a) 0)

private def entry (i : Nat) (b : UInt8) : Libp2p.IdxDel.Entry :=
  ⟨i,⟨(b :: List.replicate 31 0).toArray⟩,1,(by decide : 1 ≤ 32)⟩

private def store (m : Array Word) (a v : Word) : Array Word := m.set! (a.toNat/4) v

private def sample (n head used len : Nat) (keys : Array UInt8) : Bool := Id.run do
  let bs := (List.range len).map fun i => UInt8.ofNat (255 + 256*3 - 19*i)
  let slots := 2*n
  let start := 2048
  let index := start + 96*n
  let home := (Libp2p.Hash.digest bs).toNat % slots
  let old := (head+n-used)%n
  let rows := (List.range used).map fun i => entry ((old+i)%n) keys[i]!
  let del : Libp2p.IdxDel.Request := ⟨slots,96,entry head keys[0]!,rows⟩
  let count := min (used+1) n
  let cells : Libp2p.IdxAdd.Cells := fun i =>
    let j := (i+slots-home)%slots
    if j < count-1 then BitVec.ofNat 32 ((head+1+n-count+j)%n+1) else 0
  let q : Request := ⟨index+4*slots,start,n,index,head,used,len,pack bs 0,pack bs 8,
    pack bs 16,pack bs 24,word (2^64-1-len),word ((len+head)%2),word (2^32-1-used),del,cells⟩
  let mut m := Array.replicate (q.extent/4+4) (17#64)
  m := m.set! (1536/4) (word used)
  for j in [:slots] do
    m := m.set! (index/4+(home+j)%slots) (if j < used then word ((old+j)%n+1) else 0)
  let actual := reference (fun m a v => store m a (v.setWidth 64)) store id id 0 (word q.extent) q m
  let mut expected := m.set! (q.extent/4) (word head)
  expected := (expected.set! (1528/4) (word ((head+1)%n))).set! (1536/4) (word count)
  for j in [:slots] do
    let v := if j < count then word ((head+1+n-count+j)%n+1) else 0
    expected := expected.set! (index/4+(home+j)%slots) v
  let row := #[word len,q.id0,q.id1,q.id2,q.id3,q.now,q.status,0,q.topic,0,0,0]
  for j in [:12] do
    expected := expected.set! ((start+96*head)/4+2*j) row[j]!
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
            throw <| IO.userError s!"SeenAdd mismatch {n} {head} {used} {len}"
          cases := cases + 1
  IO.println s!"SeenAdd Lean reference passed {cases} cases"
