import Proofs.RpcSubKey

namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 3500000

def addressed (a : Args) (frame : Word) (ix : Nat) (m : Memory) :=
  (m.write64 (frame+96) (a.sub ix)).write64 (frame+104) (a.topic ix)

structure Payload (a : Args) (frame : Word) (m : Memory) (f : Fields) (ix : Nat) : Prop where
  peer : m.read64 (frame+48) = handle a.q
  sub : m.read64 (frame+72) = f.subscribe
  options : m.read64 (frame+80) = f.partialFlags
  cell : m.read64 (frame+96) = a.sub ix
  row : m.read64 (frame+104) = a.topic ix
  nameLen : m.read64 (frame+128) = word f.topic.size
  size : m.read64 (frame+192) = word (topic a.q f).length
  tag : m.read64 (frame+200) = Hash.digest (topic a.q f)
  slot : m.read64 (frame+464) = index a.q f

  name : AtBytes m (frame+208) (topic a.q f)

variable {a : Args} {f : Fields} {m n : Memory} {frame : Word} {ix pos : Nat}

theorem Payload.keep (h : Payload a frame m f ix) (lim : (topic a.q f).length ≤ 256)
    (same : Unchanged m n (frame+48) 424) : Payload a frame n f ix := by
  have field (j : Nat) (lo : 48 ≤ j) (hi : j+8 ≤ 472) :
      n.read64 (frame+word j) = m.read64 (frame+word j) := by
    have adj : frame+word j = frame+48+word (j-48) := by
      rw [BitVec.add_assoc,show (48 : Word) = word 48 from rfl,word,← BitVec.ofNat_add,Nat.add_sub_of_le lo]
    rw [adj]
    exact (same.part (by omega)).whole
  constructor
  · exact (field 48 (by decide) (by decide)).trans h.peer
  · exact (field 72 (by decide) (by decide)).trans h.sub
  · exact (field 80 (by decide) (by decide)).trans h.options
  · exact (field 96 (by decide) (by decide)).trans h.cell
  · exact (field 104 (by decide) (by decide)).trans h.row
  · exact (field 128 (by decide) (by decide)).trans h.nameLen
  · exact (field 192 (by decide) (by decide)).trans h.size
  · exact (field 200 (by decide) (by decide)).trans h.tag
  · exact (field 464 (by decide) (by decide)).trans h.slot
  · exact h.name.congr (by simpa [word,BitVec.add_assoc] using same.part (i:=160) (k:=(topic a.q f).length) (by omega))

theorem Payload.withFlag (h : Payload a frame m f ix) (lim : (topic a.q f).length ≤ 256) :
    Payload a frame (m.write64 (frame+56) f.subscribe) f ix := by
  constructor
  · rw [readAt _ frame 56 48 _ (by decide) (by decide) (by decide)]; exact h.peer
  · rw [readAt _ frame 56 72 _ (by decide) (by decide) (by decide)]; exact h.sub
  · rw [readAt _ frame 56 80 _ (by decide) (by decide) (by decide)]; exact h.options
  · rw [readAt _ frame 56 96 _ (by decide) (by decide) (by decide)]; exact h.cell
  · rw [readAt _ frame 56 104 _ (by decide) (by decide) (by decide)]; exact h.row
  · rw [readAt _ frame 56 128 _ (by decide) (by decide) (by decide)]; exact h.nameLen
  · rw [readAt _ frame 56 192 _ (by decide) (by decide) (by decide)]; exact h.size
  · rw [readAt _ frame 56 200 _ (by decide) (by decide) (by decide)]; exact h.tag
  · rw [readAt _ frame 56 464 _ (by decide) (by decide) (by decide)]; exact h.slot
  · exact h.name.congr (keepStore _ _ (separateOffsets (i:=56) (j:=208) _ (by decide) (by omega) (.inl (by decide))))

theorem Payload.make (ix : Nat) (lim : (topic a.q f).length ≤ 256)
    (data : Contents a.q frame m pos f) (name : AtBytes m (frame+208) (topic a.q f))
    (size : m.read64 (frame+192) = word (topic a.q f).length) (tag : m.read64 (frame+200) = Hash.digest (topic a.q f))
    (idx : m.read64 (frame+464) = index a.q f) :
    Payload a frame (addressed a frame ix m) f ix := by
  unfold addressed
  constructor
  · rw [readAt _ frame 104 48 _ (by decide) (by decide) (by decide), readAt _ frame 96 48 _ (by decide) (by decide) (by decide)];exact data.peer
  · rw [readAt _ frame 104 72 _ (by decide) (by decide) (by decide), readAt _ frame 96 72 _ (by decide) (by decide) (by decide)];exact data.sub
  · rw [readAt _ frame 104 80 _ (by decide) (by decide) (by decide), readAt _ frame 96 80 _ (by decide) (by decide) (by decide)];exact data.options
  · rw [readAt _ frame 104 96 _ (by decide) (by decide) (by decide), RandomBlock.store_load]
  · rw [RandomBlock.store_load]
  · rw [readAt _ frame 104 128 _ (by decide) (by decide) (by decide), readAt _ frame 96 128 _ (by decide) (by decide) (by decide)];exact data.nameLen
  · rw [readAt _ frame 104 192 _ (by decide) (by decide) (by decide), readAt _ frame 96 192 _ (by decide) (by decide) (by decide)];exact size
  · rw [readAt _ frame 104 200 _ (by decide) (by decide) (by decide), readAt _ frame 96 200 _ (by decide) (by decide) (by decide)];exact tag
  · rw [readAt _ frame 104 464 _ (by decide) (by decide) (by decide), readAt _ frame 96 464 _ (by decide) (by decide) (by decide)];exact idx

  · exact (name.congr (keepStore _ _ (separateOffsets (i:=96) (j:=208) _ (by decide) (by omega) (.inl (by decide))))).congr
      (keepStore _ _ (separateOffsets (i:=104) (j:=208) _ (by decide) (by omega) (.inl (by decide))))

theorem peerRow (g : Geometry a) (i : Nat) (hi : i < a.q.entries.length) : a.readWord (a.sub i) := by
  have bound := g.subscriptions
  rw [Nat.add_mul,Nat.one_mul] at bound
  exact Args.access (p:=a.state) (n:=a.extent) (i:=a.q.subscriptions + (a.q.peer*a.q.entries.length+i)*64)
    (by simp [Args.buffers]) (by omega)

theorem topicRowRead (g : Geometry a) (i : Nat) (hi : i < a.q.entries.length) :
    a.readWord (a.topic i+8) := by
  have bound := g.table
  intro x hx
  exact Args.data_of (n:=a.extent) (p:=a.state) (by simp [Args.buffers])
    (covers.slice (i:=a.q.table+i*456) (covers.slice (i:=8) (m:=16) hx (by decide)) (by omega))

theorem subscriptionPtr (a : Args) (i : Nat) :
    (((word a.q.peer * word a.q.entries.length + word i) <<< 6) + word a.q.subscriptions) + a.state =
      a.sub i := by
  unfold Args.sub
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.add_comm _ a.state,BitVec.add_comm _ (BitVec.ofNat 64 a.q.subscriptions)]
  congr 2
  exact BitVec.shiftLeft_eq_mul_twoPow _ _

theorem topicPtr (a : Args) (i : Nat) :
    word i * 456#64 + word a.q.table + a.state = a.topic i := by
  unfold Args.topic
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [BitVec.add_comm _ a.state,BitVec.add_comm _ (BitVec.ofNat 64 a.q.table)]

end Libp2p.RpcSub
