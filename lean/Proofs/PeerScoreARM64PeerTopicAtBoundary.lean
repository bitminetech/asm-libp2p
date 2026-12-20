import Proofs.PeerScoreARM64Headers
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


open PeerTopicAt.ARM64 in
theorem pairBoundary (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.cell) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+128)
    (arg2 : t.readReg64 x2 = c.frame+144) (link : t.readReg64 .lr = c.base+184)
    (input : t.mem.read64 (c.frame+128) = word c.a.index) (topic : t.mem.read64 (c.frame+136) = word i) :
    PeerTopicAt.ARM64.Entry c.cell t ∧
    referenceMemory t = t.mem.write64 (c.frame+144) (word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) := by
  have out := c.localAt 144 (by decide) (by decide)
  have localIn := c.localAt 128 (by decide) (by decide)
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
    change (t.mem.read64 (c.frame+136)).toNat = _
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
    · rw [state,size];exact h.frame.readState e
    · rw [arg1];exact e.stackRange (i:=128) (n:=16) (by decide)
    · rw [arg2];exact e.stackRange (i:=144) (n:=8) (by decide)
    · rw [field];exact h.frame.canRead e (e.geometry.headerRead (k:=1360) (by decide))
    · rw [topicCountAddress,state];exact h.frame.canRead e (e.geometry.headerRead (k:=1352) (by decide))
    · rw [arg1,BitVec.add_assoc]
      exact h.frame.read _ _ (e.reads _ (.inl (c.localAt 136 (by decide) (by decide))))
    · rw [arg1];exact h.frame.read _ _ (e.reads _ (.inl localIn))
    · rw [arg2];exact h.frame.write _ _ (e.writes _ (.inl out))
    · rw [state,arg1,arg2]
      exact ⟨e.geometry.stateAligned,e.slotAligned 128 (by decide) (by decide),
        e.slotAligned 144 (by decide) (by decide)⟩
    · rw [arg1,arg2]
      rintro x ⟨j,rfl⟩ (inState | inSlot)
      · rw [InState,state,size] at inState
        exact e.stateFree out _ ⟨j.val,j.isLt,rfl⟩ inState
      · rcases inSlot with inSlot | inSlot
        · obtain ⟨v,eq⟩ := inSlot
          exact e.isolated _ (c.localAt 128 (by decide) (by decide)) _ out
            (Ne.symm (c.apartAt (j:=128) (k:=144) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
        · obtain ⟨v,eq⟩ := inSlot
          rw [BitVec.add_assoc c.frame 128] at eq
          exact e.isolated _ (c.localAt 136 (by decide) (by decide)) _ out
            (Ne.symm (c.apartAt (j:=136) (k:=144) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
    · rw [arg2]
      exact fun i j eq => lib.pairApart _ (.inl (e.slot _ out _ ⟨i.val,i.isLt,rfl⟩)) ⟨j.val,j.isLt,eq⟩
    · rw [link]
      exact fun i eq => lib.pairReturn ⟨4*i.val,by omega,eq⟩
    · rw [h.stack];exact e.aligned
  · rw [referenceMemory,arg2,resultOffset,start,len,ix,ti]

end Libp2p.PeerScore.ARM64
