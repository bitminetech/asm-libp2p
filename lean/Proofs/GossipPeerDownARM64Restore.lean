import Proofs.GossipPeerDownARM64Advance
namespace Libp2p.GossipPeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000


variable {cell topic count : Word}

theorem finish (e : Boundary c s) (h : At c s t (c.base+200))
    (slots : Slots c s t.mem cell topic count) :
    ∃ u, Segment c.base t (restore c) u ∧ ScoreMeshLeave.ARM64.ABI s u ∧
      ptr u = 0 ∧ u.mem = t.mem ∧ u.fpsr = t.fpsr := by
  have ip := h.ipAt
  have stk := h.stack
  have live := h.live
  have link := slots.link
  have img := loaded e h.stable
  have g51_0 := h.stable.2.1 (c.frame) 8 (e.reads (c.frame) (.inl (.inl rfl)))
  have g51_1 := h.stable.2.1 (c.frame+8) 8 (e.reads (c.frame+8) (.inl (.inr (.inl rfl))))

  have framePtr := slots.fp
  have aligned := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have same := h.state
  simp [ScoreMeshLeave.ARM64.retained,ambient,h.stack,h.live,e.live] at same
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.lr,Reg.x29] at ip stk live link img g51_0 g51_1 framePtr aligned
  let path : List (Fin 53) := [50, 51, 52]
  let u := roll c.base t path
  have run : Located c.base t path ∧ trace c.base t path = restore c ∧
      ScoreMeshLeave.ARM64.ABI s u ∧
      ptr u = 0 ∧ u.mem = t.mem ∧ u.fpsr = t.fpsr := by
    simp [u,path,trace,Located,roll,restore,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,ScoreMeshLeave.ARM64.ABI,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.lr,Reg.x29,ip,stk,live,link,img,g51_0,g51_1,framePtr,aligned,same,e.sp,e.live,e.link]

    refine ⟨by simpa [State.readReg64,Reg.lr,RegFile.read] using e.link.symm,?_,h.vectors⟩
    intro i hi
    by_cases x : i = 29#5
    · subst i; simp
    by_cases y : i = 30#5
    · subst i; simpa [State.readReg64,Reg.lr,RegFile.read] using e.link.symm
    have prev := h.regs i hi x y
    have nz : i ≠ 0#5 := by bv_omega
    simp [State.readReg64,RegFile.read] at prev
    simp [x,y,nz,prev]
  exact ⟨_,run.2.1 ▸ run.1.run,run.2.2⟩

end Libp2p.GossipPeerDown.ARM64
