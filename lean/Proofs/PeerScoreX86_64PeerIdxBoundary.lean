import Proofs.PeerScoreX86_64Headers
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open PeerIdx.X86_64 in
theorem indexBoundary (e : Boundary rights c s) (lib : Linked rights c s)
    (h : Via c s t c.peerIndex)
    (state : t.regs.rdi = c.a.state) (arg1 : t.regs.rsi = c.frame+48)
    (arg2 : t.regs.rdx = c.frame+56) (link : t.mem.readSize .q t.regs.rsp = c.base+83)
    (input : t.mem.readSize .q (c.frame+48) = word (PeerAt.slotOffset c.a.peers c.a.index)) :
    PeerIdx.X86_64.Entry c.peerIndex t ∧
    referenceMemory t = t.mem.writeSize .q (c.frame+56) (word c.a.index) := by
  have out := c.localAt 56 (by decide) (by decide)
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
    · rw [state,size];exact lib.stateCanonical
    · rw [arg1];exact e.stackRange (i:=48) (n:=8) (by decide)
    · rw [arg2];exact e.stackRange (i:=56) (n:=8) (by decide)
    · rw [state,arg1,arg2]
      exact ⟨e.geometry.stateAligned,e.slotAligned 48 (by decide) (by decide),
        e.slotAligned 56 (by decide) (by decide)⟩
    · rw [field];exact lib.headerCanonical e (k:=1328) (by decide)
    · rw [arg1];exact lib.slotCanonical (k:=48) (by decide)
    · rw [arg2];exact lib.slotCanonical (k:=56) (by decide)
    · rw [h.stack];exact fun i => lib.stackCanonical _ (e.privateLink _ ⟨i.val,i.isLt,rfl⟩)
    · rw [h.stack];exact e.privateSlot.2
    · rw [arg1,arg2]
      rintro x ⟨j,rfl⟩ (inState | inSlot)
      · rw [InState,state,size] at inState
        exact e.stateFree out _ ⟨j.val,j.isLt,rfl⟩ inState
      · obtain ⟨v,eq⟩ := inSlot
        exact e.isolated _ (c.localAt 48 (by decide) (by decide)) _ out
          (Ne.symm (c.apartAt (j:=48) (k:=56) (by decide) (by decide))) _ ⟨j.val,j.isLt,rfl⟩ ⟨v.val,v.isLt,eq⟩
    · rw [arg2,h.stack]
      exact fun i j eq => e.splitStack _ (c.within out _ ⟨i.val,i.isLt,rfl⟩) ⟨j.val,j.isLt,eq⟩
    · rw [arg2]
      exact fun i j eq => lib.indexApart _ (.inl (e.slot _ out _ ⟨i.val,i.isLt,rfl⟩)) ⟨j.val,j.isLt,eq⟩
    · rw [link];exact e.peerIndexRet
    · rw [link]
      have bound : ∀ j ∈ PeerIdx.X86_64.offsets, j < PeerIdx.X86_64.image.length := by decide
      exact fun j hj eq => lib.indexReturn ⟨j,bound j hj,eq⟩
  · rw [referenceMemory,arg2,resultIndex,start,ix,PeerIdx.slotIndex_slotOffset]

end Libp2p.PeerScore.X86_64
