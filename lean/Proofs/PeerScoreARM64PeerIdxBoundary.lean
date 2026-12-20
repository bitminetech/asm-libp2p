import Proofs.PeerScoreARM64Headers
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


open PeerIdx.ARM64 in
theorem indexBoundary (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.peerIndex)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+112)
    (arg2 : t.readReg64 x2 = c.frame+120) (link : t.readReg64 .lr = c.base+84)
    (input : t.mem.read64 (c.frame+112) = word (PeerAt.slotOffset c.a.peers c.a.index)) :
    PeerIdx.ARM64.Entry c.peerIndex t ∧
    referenceMemory t = t.mem.write64 (c.frame+120) (word c.a.index) := by
  have out := c.localAt 120 (by decide) (by decide)
  have localIn := c.localAt 112 (by decide) (by decide)
  have size : stateSize t = c.a.extent := by rw [stateSize,state];exact h.frame.size e
  have field : tableField t = c.a.state + 1328 := by rw [tableField,state];try rfl
  have start : (tableStart t).toNat = c.a.peers := by rw [tableStart,field];exact h.frame.peers e

  have len : tableCount t = c.a.q.entries.length := by
    rw [tableCount,field,BitVec.add_assoc];exact h.frame.peerCount e
  have ix : (inputOffset t).toNat = PeerAt.slotOffset c.a.peers c.a.index := by
    have fit := e.geometry.peerSlot.1
    have range := e.geometry.stateRange
    rw [inputOffset,arg1,input]; exact wordExact _ (by omega)
  constructor
  · constructor
    · exact lib.indexLoaded h.frame
    · exact h.live
    · exact h.ipAt
    · rw [size,start,len]; exact e.geometry.peers
    · rw [start,len,ix]; exact e.geometry.peerIndex
    · rw [state,size];exact Nat.le_of_lt e.geometry.stateRange
    · rw [state,size];exact h.frame.readState e
    · rw [arg1];exact e.stackRange (i:=112) (n:=8) (by decide)
    · rw [arg2];exact e.stackRange (i:=120) (n:=8) (by decide)
    · rw [field];exact h.frame.canRead e (e.geometry.headerRead (k:=1328) (by decide))
    · rw [arg1];exact h.frame.read _ _ (e.reads _ (.inl localIn))
    · rw [arg2];exact h.frame.write _ _ (e.writes _ (.inl out))
    · rw [state,arg1,arg2]
      exact ⟨e.geometry.stateAligned,e.slotAligned 112 (by decide) (by decide),
        e.slotAligned 120 (by decide) (by decide)⟩
    · rw [arg1,arg2]
      rintro x ⟨j,rfl⟩ (inState | inSlot)
      · rw [InState,state,size] at inState
        exact e.stateFree out _ ⟨j.val,j.isLt,rfl⟩ inState
      · obtain ⟨v,eq⟩ := inSlot
        exact e.isolated _ (c.localAt 112 (by decide) (by decide)) _ out
          (Ne.symm (c.apartAt (j:=112) (k:=120) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
    · rw [arg2]
      exact fun i j eq => lib.indexApart _ (.inl (e.slot _ out _ ⟨i.val,i.isLt,rfl⟩)) ⟨j.val,j.isLt,eq⟩
    · rw [link]
      exact fun i eq => lib.indexReturn ⟨4*i.val,by omega,eq⟩
    · rw [h.stack];exact e.aligned
  · rw [referenceMemory,arg2,resultIndex,start,ix,PeerIdx.slotIndex_slotOffset]

end Libp2p.PeerScore.ARM64
