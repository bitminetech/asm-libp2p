import Proofs.ScoreMeshLeaveX86_64Memory
namespace Libp2p.ScoreMeshLeave.X86_64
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

theorem absent (e : Boundary r b s q)
    (h0 : enabled q) (h1 : occupied q) (h2 : ¬configured q) :
    ∃ t, Segment r b s (events b s q) t ∧ Complete s t q := by
  let path : List (Fin 27) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 25, 26]
  have he : ¬eligible q := by
    intro h
    exact h2 h.1.2.1
  have hc : ¬charge .x86_64 q := fun h => he h.1
  have g0 : q.scoring ≠ 0#64 := by simpa [enabled] using h0
  have g1 : q.used ≠ 0#64 := by simpa [occupied] using h1
  have g2 : q.flags &&& 2#64 = 0#64 := by simpa [configured] using h2
  obtain ⟨v0,v1,v2,_,_,_,_,_,_,_⟩ := e.fields
  have a0 := e.scoring
  have a1 := e.used
  have a2 := e.flags
  have can := e.canonicalRet
  have exit := e.exitPC
  simp [ret,read] at v0 v1 v2 can exit a0 a1 a2
  have all : Located b s path ∧ trace s path = events b s q ∧
      (∀ o ∈ events b s q, permits r o) ∧ Complete s (roll s path) q := by
    simp [events,route,path,Complete,ABI,trace,Located,roll,effect,load,test,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,MplexEmit.X86_64.belowEq,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      Cpu.setXmm,Cpu.getXmm,Xmms.set,Xmms.get,saved,compareLow,arith,
      BehaviourPenalty.X86_64.Masked,cmpBelow,exit,can,e.masked,e.rounding,
      result,applyUpdate,reference,finalFlags,updated,Binary64.penalty,
      he,hc,h0,h1,h2,g0,g1,g2,v0,v1,v2,a0,a1,a2]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreMeshLeave.X86_64
