import Proofs.ConnProposeMuxerX86_64Memory
namespace Libp2p.ConnProposeMuxer.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem full (e : Boundary r b s q) (hf : ¬fits q) :
    ∃ u, Segment r b s (start b s q) u ∧ Preserved s u ∧ u.regs.rax = 1 ∧ u.mem = s.mem := by
  let path : List (Fin 28) := [0, 1, 2, 24, 25]
  obtain ⟨us,fl,mux,_⟩ := e.fields
  have cap := capacity e.valid
  have gu := e.used
  have can := e.canonicalRet
  have gc41 := e.c41
  have gc53 := e.c53
  have gc103 := e.c103
  simp [read,write,ret,BitVec.add_assoc,word,BitVec.ofNat_add,dest] at us fl mux gu cap can gc41 gc53 gc103
  have all : Located b s path ∧ trace s path = start b s q ∧
      (∀ o ∈ start b s q, permits r o) ∧
      Preserved s (roll s path) ∧ (roll s path).regs.rax = 1 ∧ (roll s path).mem = s.mem := by
    simp [start,path,Cursor,word,Preserved,Kept,trace,Located,roll,effect,effectWith,load,store,mark,test,maskTest,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c41,e.c53,e.c83,e.c103,e.c109,logicTest,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 34#64 = 34#64 by decide),
      hf,us,fl,mux,gu,cap,can,gc41,gc53,gc103]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ConnProposeMuxer.X86_64
