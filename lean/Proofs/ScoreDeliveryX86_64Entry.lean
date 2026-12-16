import Proofs.ScoreDeliveryX86_64Memory
namespace Libp2p.ScoreDelivery.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

open BehaviourPenalty.X86_64 (Masked stickyBits)
open X86.SoftFloat

theorem toFirst (e : Boundary r b s q) (h : Ready b s t q) :
    ∃ u, Segment r b t (firstTrace b s) u ∧
      AtSite s u q (if q.first = 0 then b+154 else b+108) s.mem s.mxcsr := by
  obtain ⟨mem,pc,live,stack,ptr,arg,topic,k⟩ := h
  have held := savedEq k
  simp [saved] at held
  obtain ⟨_,_,_,_,_,_,_,_,_,csr,_⟩ := k
  obtain ⟨_,_,first,_⟩ := e.fields
  have f := e.first
  have j := e.c154
  simp [read] at first f j
  by_cases z : q.first = 0#64
  · let path : List (Fin 55) := [21, 22, 23, 24, 25]
    have all : Located b t path ∧ trace t path = firstTrace b s ∧
        (∀ o ∈ firstTrace b s, permits r o) ∧
        AtSite s (roll t path) q (if q.first = 0 then b+154 else b+108) s.mem s.mxcsr := by
      simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
      instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
      BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,firstTrace,e.codeImage,f,arg,first,z,j]
    exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩
  · let path : List (Fin 55) := [21, 22, 23, 24, 25]
    have all : Located b t path ∧ trace t path = firstTrace b s ∧
        (∀ o ∈ firstTrace b s, permits r o) ∧
        AtSite s (roll t path) q (if q.first = 0 then b+154 else b+108) s.mem s.mxcsr := by
      simp [path,AtSite,trace,Located,roll,effect,load,plus,test,permits,observationAt,
      instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.zero,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,ShellSize.X86_64.trunc_quad,
      (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.setXmm,Cpu.getXmm,
      BehaviourPenalty.X86_64.Masked,pc,live,mem,ptr,topic,stack,csr,saved,held,firstTrace,e.codeImage,f,arg,first,z,j]
    exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreDelivery.X86_64
