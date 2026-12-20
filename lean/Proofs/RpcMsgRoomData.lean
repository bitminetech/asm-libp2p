import Proofs.RpcMsgChanged

namespace Libp2p.RpcMsg
open Arm64
variable {a : Args} {f : Fields} {m t : Memory} {frame h : Word} {j pos : Nat}

theorem needed (small : f.topic.size ≤ 256) :
    (word f.topic.size + 63) &&& (-8) = word (size f) := by
  have eq : ∀ i : Fin 257, (word i.val + 63) &&& (-8) =
      word (56 + (i.val+7)/8*8) := by decide +kernel
  exact eq ⟨_,Nat.lt_succ_of_le small⟩

theorem roomTest (g : Geometry a) (small : f.topic.size ≤ 256) :
    (word (size f) ≤ word a.q.capacity - (word a.q.first + word a.q.count) ↔ fits a.q f) := by
  have ok : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  have bound : a.q.capacity < 2^64 := g.list.sizeFits
  let r := a.q.capacity - (a.q.first+a.q.count)
  have len : size f < 2^64 := by unfold size;omega
  have room : r < 2^64 := by unfold r;omega
  have eq : word r + (word a.q.first + word a.q.count) = word a.q.capacity := by
    unfold word r
    rw [←BitVec.ofNat_add,←BitVec.ofNat_add,Nat.sub_add_cancel ok]
  have sub := (congrArg (· - (word a.q.first + word a.q.count)) eq.symm).trans (BitVec.add_sub_cancel _ _)
  rw [sub]
  change (word (size f)).toNat ≤ (word r).toNat ↔ size f ≤ r
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt len,Nat.mod_eq_of_lt room]

structure Pending (a : Args) (frame : Word) (m : Memory) (f : Fields) (j : Nat) (h : Word) : Prop where
  owner : m.read64 (frame+48) = handle a.q
  offset : m.read64 (frame+72) = position a.q f.payload
  length : m.read64 (frame+80) = word f.payload.size
  target : m.read64 (frame+96) = a.state+slot a.q j
  ticket : m.read64 (frame+104) = pendingHandle j h
  topicLen : m.read64 (frame+128) = word f.topic.size
  topicId : m.read64 (frame+464) = index a.q f
  dest : m.read64 (frame+480) = a.dest
  sizeAt : m.read64 (frame+488) = word (size f)
  count : m.read64 (frame+496) = word (a.q.count+size f)
  name : AtBytes m (frame+208) (topic a.q f)

theorem Pending.congr (h0 : Pending a frame m f j h)
    (eq : ∀ k : Nat, 48 ≤ k → k ≤ 496 → k % 8 = 0 →
      t.read64 (frame+word k) = m.read64 (frame+word k))
    (bytes : Unchanged m t (frame+208) (topic a.q f).length) :
    Pending a frame t f j h := by
  constructor
  · exact (eq 48 (by decide) (by decide) (by decide)).trans h0.owner
  · exact (eq 72 (by decide) (by decide) (by decide)).trans h0.offset
  · exact (eq 80 (by decide) (by decide) (by decide)).trans h0.length
  · exact (eq 96 (by decide) (by decide) (by decide)).trans h0.target
  · exact (eq 104 (by decide) (by decide) (by decide)).trans h0.ticket
  · exact (eq 128 (by decide) (by decide) (by decide)).trans h0.topicLen
  · exact (eq 464 (by decide) (by decide) (by decide)).trans h0.topicId
  · exact (eq 480 (by decide) (by decide) (by decide)).trans h0.dest
  · exact (eq 488 (by decide) (by decide) (by decide)).trans h0.sizeAt
  · exact (eq 496 (by decide) (by decide) (by decide)).trans h0.count
  · exact h0.name.congr bytes

theorem madePending (j : Nat) (h : Word) (data : Contents a.q frame m pos f)
    (idx : m.read64 (frame+464) = index a.q f)
    (name : AtBytes m (frame+208) (topic a.q f)) (fit : (topic a.q f).length ≤ 256) :
    Pending a frame (((((m.write64 (frame+96) (a.state+slot a.q j)).write64 (frame+104) (pendingHandle j h)).write64 (frame+480) (a.dest)).write64 (frame+488) (word (size f))).write64 (frame+496) (word (a.q.count+size f))) f j h := by
  constructor
  · rw [readAt _ frame 496 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 48 _ (by decide) (by decide) (by decide),
      readAt _ frame 96 48 _ (by decide) (by decide) (by decide)];exact data.peer
  · rw [readAt _ frame 496 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 72 _ (by decide) (by decide) (by decide),
      readAt _ frame 96 72 _ (by decide) (by decide) (by decide)];exact data.data
  · rw [readAt _ frame 496 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 80 _ (by decide) (by decide) (by decide),
      readAt _ frame 96 80 _ (by decide) (by decide) (by decide)];exact data.dataLen
  · rw [readAt _ frame 496 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 96 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 96 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 496 104 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 104 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 104 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 496 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 128 _ (by decide) (by decide) (by decide),
      readAt _ frame 96 128 _ (by decide) (by decide) (by decide)];exact data.nameLen
  · rw [readAt _ frame 496 464 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 464 _ (by decide) (by decide) (by decide),
      readAt _ frame 480 464 _ (by decide) (by decide) (by decide),
      readAt _ frame 104 464 _ (by decide) (by decide) (by decide),
      readAt _ frame 96 464 _ (by decide) (by decide) (by decide)];exact idx
  · rw [readAt _ frame 496 480 _ (by decide) (by decide) (by decide),
      readAt _ frame 488 480 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [readAt _ frame 496 488 _ (by decide) (by decide) (by decide),
      RandomBlock.store_load]
  · rw [RandomBlock.store_load]
  · apply AtBytes.congr name
    apply Unchanged.trans _ (keepStore _ _ (separateOffsets (i:=496) (j:=208) _ (by decide) (by omega) (by omega)))
    apply Unchanged.trans _ (keepStore _ _ (separateOffsets (i:=488) (j:=208) _ (by decide) (by omega) (by omega)))
    apply Unchanged.trans _ (keepStore _ _ (separateOffsets (i:=480) (j:=208) _ (by decide) (by omega) (by omega)))
    apply Unchanged.trans _ (keepStore _ _ (separateOffsets (i:=104) (j:=208) _ (by decide) (by omega) (by omega)))
    exact (keepStore _ _ (separateOffsets (i:=96) (j:=208) _ (by decide) (by omega) (by omega)))

end Libp2p.RpcMsg
