import Proofs.GossipPeerDownX86_64Advance
namespace Libp2p.GossipPeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000


variable {cell topic count : Word}

theorem finish (e : Boundary rights c s) (h : At c s t (c.base+251))
    (slots : Slots c s t.mem cell topic count) :
    ∃ u, Segment rights c.base t (restore c) u ∧ ScoreMeshLeave.X86_64.ABI s u ∧
      u.regs.rax = 0 ∧ u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
  have ip := h.ipAt
  have stk := h.stack
  have live := h.live
  have link := slots.link
  have img := loaded e h.stable
  have g60_0 := (e.reads (c.stack) (.inr (.inr (.inr rfl))))

  have same := h.saved
  have lr : ScoreMeshLeave.X86_64.ret s = c.caller := e.link
  simp [word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,ptr,read,ret,ScoreMeshLeave.X86_64.ret] at ip stk live link img g60_0
  let path : List (Fin 61) := [58, 59, 60]
  let u := roll t path
  have run : Located c.base t path ∧ trace t path = restore c ∧
      (∀ o ∈ restore c, permits rights o) ∧ ScoreMeshLeave.X86_64.ABI s u ∧
      u.regs.rax = 0 ∧ u.mem = t.mem ∧ u.mxcsr = t.mxcsr := by
    simp [u,path,trace,Located,roll,restore,effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      ScoreMeshLeave.X86_64.saved,destination,ScoreMeshLeave.X86_64.ABI,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,ptr,read,ret,ScoreMeshLeave.X86_64.ret,ip,stk,live,link,img,g60_0,same,e.sp,e.resume,e.link,lr,Regs.get,Value.writeView,zero]

    refine ⟨?_,?_⟩
    · simpa [ret,read,e.sp] using e.link.symm
    · simpa [ScoreMeshLeave.X86_64.saved] using same
  exact ⟨_,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2.1),run.2.2.2⟩

end Libp2p.GossipPeerDown.X86_64
