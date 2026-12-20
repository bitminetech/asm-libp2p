import Proofs.RpcPartialData
import Proofs.PeerEvictARM64Equal

namespace Libp2p.RpcPartial
open Arm64
set_option maxHeartbeats 3000000

variable {a : Args} {q : Request} {frame x p : Word} {m t u : Memory} {f : Fields}
variable {bs : List UInt8} {pos : Nat}

theorem Untouched.wordAt (h : Untouched a m t) (ok : a.readWord x) :
    t.read64 x = m.read64 x := Unchanged.whole (fun y hy => h y (ok y hy))

theorem Args.access {n i : Nat} (mem : (p,n) ∈ a.buffers) (fit : i+8 ≤ n) :
    a.readWord (p+word i) := fun _ hx => data_of mem (hx.slice fit)

theorem Args.firstWord {n : Nat} (mem : (p,n) ∈ a.buffers) (fit : 8 ≤ n) :
    a.readWord p := fun _ hx => data_of mem (hx.within fit)

theorem Geometry.atHeader (g : Geometry a) (i : Nat) (ok : i+8 ≤ 2008) :
    a.readWord (a.state+word i) :=
  Args.access (n:=a.extent) (by simp [Args.buffers]) (Nat.le_trans ok g.header)

theorem Geometry.inPacket (g : Geometry a) (b : Bounded a.q.bytes.length f) :
    ∀ x, covers (a.state+word (a.q.offset+f.topic.start)) (topic a.q f).length x → a.data x := by
  intro x hx
  rw [topic_length b] at hx
  have fit := b.topic.1
  have bound := g.packet
  exact Args.data_of (n:=a.extent) (p:=a.state) (by simp [Args.buffers]) (hx.slice (by omega))

theorem inputName (g : Geometry a) (input : Inputs a m.read64 m.read8) (same : Untouched a m t)
    (b : Bounded a.q.bytes.length f) :
    AtBytes t (a.state+word (a.q.offset+f.topic.start)) (topic a.q f) := by
  apply AtBytes.iff.mpr
  intro j hj
  rw [same _ (g.inPacket b _ ⟨j,hj,rfl⟩)]
  rw [topic_length b] at hj
  have inside := b.topic.1
  have addr : a.state+word (a.q.offset+f.topic.start)+word j =
      a.state+word a.q.offset+word (f.topic.start+j) := by simp [word,BitVec.ofNat_add,BitVec.add_assoc]
  rw [addr,input.bytes _ (by omega)]
  simp [topic,hj,List.getElem?_drop]

def tagAt (frame : Word) (q : Request) (f : Fields) (m : Memory) :=
  TopicFind.Stored m.read8 (frame+200) (TopicFind.name (query q f))

theorem tagWrite (q : Request) (f : Fields) (data : AtBytes m (frame+208) (topic q f))
    (lim : (topic q f).length ≤ 256) :
    tagAt frame q f (m.write64 (frame+200) (Hash.digest (topic q f))) := by
  rw [tagAt,keyName]
  exact tagged _ data lim

theorem tagAt.congr (h : tagAt frame q f m) (lim : (topic q f).length ≤ 256)
    (same : Unchanged m t (frame+200) 264) : tagAt frame q f t := by
  apply keepStored h
  intro x hx
  apply same
  apply hx.within
  simp [keyName,TopicFind.tag]
  omega

theorem findData (g : Geometry a) (input : Inputs a m.read64 m.read8) (same : Untouched a m t)
    (size : t.read64 (frame+192) = word (topic a.q f).length)
    (data : tagAt frame a.q f t) :
    TopicFind.DataAt t.read64 t.read8 a.state (frame+192) (query a.q f) := by
  refine ⟨(same.wordAt (g.atHeader 1344 (by decide))).trans input.table,
    (same.wordAt (g.atHeader 1352 (by decide))).trans input.entries,size,?_,?_⟩
  · unfold TopicFind.proposal
    rw [BitVec.add_assoc]
    exact data
  · apply keepRows g.rows input.rows
    exact (same.buffer (p:=a.state) (n:=a.extent) (by simp [Args.buffers])).part g.table

theorem Contents.staged (h : Contents q frame m pos f) (lim : bs.length ≤ 256) :
    Contents q frame (storeBytes Memory.write8 m (frame+208) bs) pos f := by
  apply h.congr
  intro j _ hi _
  exact ((wroteBytes _ _ _).region (separateOffsets (i:=j) (j:=208) _ (by omega) (by omega)
    (.inl (by omega)))).whole

theorem stagedSize (m : Memory) (frame : Word) (bs : List UInt8) (lim : bs.length ≤ 256) :
    (storeBytes Memory.write8 (m.write64 (frame+192) (word bs.length)) (frame+208) bs).read64
      (frame+192) = word bs.length :=
  (((wroteBytes _ _ _).region (separateOffsets (i:=192) (j:=208) _ (by decide) (by omega)
    (.inl (by decide)))).whole).trans (PeerEvict.ARM64.readWordWrite _ _ _)

end Libp2p.RpcPartial
