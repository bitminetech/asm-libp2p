import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open PeerTopicAt.X86_64 in
theorem pairBoundary (e : Boundary rights c s) (lib : Linked rights c s)
    (h : Via c s t c.cell) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.regs.rdi = c.a.state) (arg1 : t.regs.rsi = c.frame+64)
    (arg2 : t.regs.rdx = c.frame+80) (link : t.mem.readSize .q t.regs.rsp = c.base+222)
    (input : t.mem.readSize .q (c.frame+64) = word c.a.index) (topic : t.mem.readSize .q (c.frame+72) = word i) :
    PeerTopicAt.X86_64.Entry c.cell t ∧
    referenceMemory t = t.mem.writeSize .q (c.frame+80) (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) := by
  have out := c.localAt 80 (by decide) (by decide)
  have size : stateSize t = c.a.extent := by rw [stateSize,state];exact h.frame.size e
  have field : tableField t = c.a.state + 1360 := by rw [tableField,state];try rfl
  have start : (tableStart t).toNat = c.a.rows := by rw [tableStart,field];exact h.frame.rows e

  have small : i < 2^64 := by
    have len := e.geometry.topics.countBound
    unfold TopicAt.maxTopics at len
    omega

  have peers : peerCount t = c.a.q.entries.length := by
    rw [peerCount,state];exact h.frame.peerCount e
  have len : (topicCount t).toNat = c.a.q.topicCount := by
    rw [topicCount,topicCountAddress,state];exact h.frame.topicCount e
  have ix : (peerIndex t).toNat = c.a.index := by
    have fit := e.geometry.peer
    have max := e.geometry.peers.countBound
    unfold PeerAt.maxPeers at max
    rw [peerIndex,arg1,input];exact wordExact _ (by omega)
  have ti : (topicIndex t).toNat = i := by
    rw [topicIndex,arg1,BitVec.add_assoc]
    change (t.mem.readSize .q (c.frame+72)).toNat = _
    rw [topic];exact wordExact _ small
  constructor
  · constructor
    · exact lib.pairLoaded h.frame
    · exact h.live
    · exact h.ipAt
    · rw [size,start,peers,len]; exact e.geometry.rows
    · rw [ix,peers]; exact e.geometry.peer
    · rw [ti,len]; exact hi
    · rw [state,size];exact Nat.le_of_lt e.geometry.stateRange
    · rw [state,size];exact lib.stateCanonical
    · rw [arg1];exact e.stackRange (i:=64) (n:=16) (by decide)
    · rw [arg2];exact e.stackRange (i:=80) (n:=8) (by decide)
    · rw [state,arg1,arg2]
      exact ⟨e.geometry.stateAligned,e.slotAligned 64 (by decide) (by decide),
        e.slotAligned 80 (by decide) (by decide)⟩
    · rw [topicCountAddress,state];exact lib.headerCanonical e (k:=1352) (by decide)
    · rw [field];exact lib.headerCanonical e (k:=1360) (by decide)
    · rw [arg1];exact lib.slotCanonical (k:=64) (by decide)
    · rw [arg2];exact lib.slotCanonical (k:=80) (by decide)
    · rw [h.stack];exact fun i => lib.stackCanonical _ (e.privateLink _ ⟨i.val,i.isLt,rfl⟩)
    · rw [h.stack];exact e.privateSlot.2
    · rw [arg1,arg2]
      rintro x ⟨j,rfl⟩ (inState | inSlot)
      · rw [InState,state,size] at inState
        exact e.stateFree out _ ⟨j.val,j.isLt,rfl⟩ inState
      · rcases inSlot with inSlot | inSlot
        · obtain ⟨v,eq⟩ := inSlot
          exact e.isolated _ (c.localAt 64 (by decide) (by decide)) _ out
            (Ne.symm (c.apartAt (j:=64) (k:=80) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
        · obtain ⟨v,eq⟩ := inSlot
          rw [BitVec.add_assoc c.frame 64] at eq
          exact e.isolated _ (c.localAt 72 (by decide) (by decide)) _ out
            (Ne.symm (c.apartAt (j:=72) (k:=80) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
    · rw [arg2,h.stack]
      exact fun i j eq => e.splitStack _ (c.within out _ ⟨i.val,i.isLt,rfl⟩) ⟨j.val,j.isLt,eq⟩
    · rw [arg2]
      exact fun i j eq => lib.pairApart _ (.inl (e.slot _ out _ ⟨i.val,i.isLt,rfl⟩)) ⟨j.val,j.isLt,eq⟩
    · rw [link];exact e.cellRet
    · rw [link]
      have bound : ∀ j ∈ PeerTopicAt.X86_64.offsets, j < PeerTopicAt.X86_64.image.length := by decide
      exact fun j hj eq => lib.pairReturn ⟨j,bound j hj,eq⟩
  · rw [referenceMemory,arg2,resultOffset,start,len,ix,ti]

end Libp2p.PeerScore.X86_64
