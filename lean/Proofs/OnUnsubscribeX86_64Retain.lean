import Proofs.OnUnsubscribeX86_64Sending

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem retainTopic (e : Boundary rights c s)
    (h : AnnounceDone c s t i) (yes : active c.a.q i) (test : ¬release c.a i (view t.mem)) :
    ∃ u, Segment rights c.base t (tidyEvents c i) u ∧ At c s u (c.base+434) ∧
      tidy c.a i (published c s i) (project c.a (view u.mem)) := by
  have hi := targetBound yes.1
  unfold release at test
  simp only [← readView] at test
  have bits : peek t.mem (c.a.topic i+8) ||| peek t.mem (c.a.topic i+312) ||| peek t.mem (c.a.topic i+288) ||| peek t.mem (c.a.topic i+296) ≠ 0#64 :=
    fun h => test ((TopicTidy.gate _ _ _ _).mp h)
  simp only [readView] at test
  change ¬release c.a i (view t.mem) at test
  have prior : tidy c.a i (published c s i) (project c.a (view t.mem)) := by
    refine ⟨_,h.prior,?_⟩
    rw [if_neg test]
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val24 := h.rack.place
  rw [← readView] at val24
  have grantval24 := (e.reads (c.frame+24) (.inl (.inr (.inl rfl))))
  have read8 := (e.reads (c.a.topic i+8) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inl rfl)))⟩))))))
  have read312 := (e.reads (c.a.topic i+312) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inl rfl))))⟩))))))
  have read288 := (e.reads (c.a.topic i+288) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inl rfl)))))⟩))))))
  have read296 := (e.reads (c.a.topic i+296) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr (.inr (.inr rfl)))))⟩))))))
  have branch := e.target 434 (by decide)
  simp [-BitVec.or_eq_zero_iff,word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive loaded0 val24 grantval24 read8 read312 read288 read296 branch bits
  let path : List (Fin 97) := [87, 88, 89, 90, 91, 92]
  have run : Located c.base t path ∧ trace t path = (tidyEvents c i) ∧ (∀ o ∈ (tidyEvents c i), permits rights o) := by
    simp [-BitVec.or_eq_zero_iff,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,bits]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [-BitVec.or_eq_zero_iff,u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,bits]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,
    by rw [mem];exact prior⟩
  · simp [-BitVec.or_eq_zero_iff,u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,bits]
  · simpa [-BitVec.or_eq_zero_iff,u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,bits] using h.keep
  all_goals simp [-BitVec.or_eq_zero_iff,u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,bits]

end Libp2p.OnUnsubscribe.X86_64
