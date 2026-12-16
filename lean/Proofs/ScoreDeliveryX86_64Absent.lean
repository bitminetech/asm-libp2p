import Proofs.ScoreDeliveryX86_64Segments
import Proofs.ScoreDeliveryReference
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Memory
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

theorem absent (e : Boundary r b s q) (hsc : enabled q) (hu : occupied q) (hf : ¬configured q) :
    ∃ u, Segment r b s (visits b s q) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = s.mem := by
  let path : List (Fin 55) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  obtain ⟨peer,topic,_,sc,st,cnt,mt,us,fl,_⟩ := e.fields
  have gt := e.topic
  have gc := e.scoring
  have testS : (q.scoring = 0#64) ↔ False := by
    simpa [enabled] using hsc
  have gs := e.startField
  have gu := e.used
  have testU : (q.used = 0#64) ↔ False := by
    simpa [occupied] using hu
  have gf := e.flags
  have testF : (q.flags &&& 2#64 = 0#64) ↔ True := by
    simpa [configured] using hf
  have j53 := e.c53
  have j56 := e.c56
  have can := e.canonicalRet
  simp [read,write,ret,BitVec.add_assoc,word,BitVec.ofNat_add,topicSlot,cell] at topic sc gt gc testS st us gs gu testU fl gf testF j53 j56 can
  have all : Located b s path ∧ trace s path = visits b s q ∧
      (∀ o ∈ visits b s q, permits r o) ∧
      Preserved s (roll s path) ∧ (roll s path).regs.rax = 0 ∧ (roll s path).mem = s.mem := by
    simp [visits,route,path,Ready,word,BitVec.ofNat_add,topicSlot,cell,Preserved,Kept,trace,Located,roll,effect,load,plus,test,OnStreamClose.X86_64.shiftRight32,OnStreamClose.X86_64.advanced,ShellSize.X86_64.multiplied,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      OnStreamClose.X86_64.zero,Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,e.readReturn,
      e.c53,e.c56,OnStreamClose.X86_64.shiftFlag,OnStreamClose.X86_64.aeFlag,OnStreamClose.X86_64.neFlag,OnStreamClose.X86_64.logic_ne,Slot.X86_64.trunc_double,OnStreamClose.X86_64.twice,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.eqFlag,
      ShellSize.X86_64.trunc_quad,(show Value.trunc .d 0#64 = 0#64 by decide),
      (show Value.trunc .d 1#64 = 1#64 by decide),(show Value.trunc .d 28#64 = 28#64 by decide),
      hsc,hu,hf,topic,sc,gt,gc,testS,st,us,gs,gu,testU,fl,gf,testF,j53,j56,can,BitVec.add_comm _ s.regs.rdi,BitVec.mul_comm (word q.topics)]
  exact ⟨_,all.2.1 ▸ all.1.run e.code (all.2.1.symm ▸ all.2.2.1),all.2.2.2⟩

end Libp2p.ScoreDelivery.X86_64
