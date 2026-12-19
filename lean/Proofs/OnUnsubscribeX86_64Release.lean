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

theorem releaseTopic (e : Boundary rights c s)
    (h : AnnounceDone c s t i) (yes : active c.a.q i) (test : release c.a i (view t.mem)) :
    ∃ u, Segment rights c.base t (tidyEvents c i ++ clearEvents c i) u ∧ At c s u (c.base+434) ∧
      tidy c.a i (published c s i) (project c.a (view u.mem)) := by
  have hi := targetBound yes.1
  unfold release at test
  simp only [← readView] at test
  have bits : peek t.mem (c.a.topic i+8) ||| peek t.mem (c.a.topic i+312) ||| peek t.mem (c.a.topic i+288) ||| peek t.mem (c.a.topic i+296) = 0#64 :=
    (TopicTidy.gate _ _ _ _).mpr test
  simp only [readView] at test
  change release c.a i (view t.mem) at test
  have data : ∃ j, active c.a.q j ∧ (c.a.topic i = c.a.topic j+8 ∨ c.a.topic i = c.a.topic j) :=
    ⟨i,yes,.inr rfl⟩
  let a := (view t.mem).write64 (c.a.topic i) 0
  have saved : Slots c s a := savedData e h.saved (fun _ => Args.edit e.geometry data)
  have prior : tidy c.a i (published c s i) (project c.a a) := by
    refine ⟨_,h.prior,?_⟩
    rw [if_pos test]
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
  let w := poke t.mem (c.a.topic i) 0
  have fr : Same c s w := Same.writeAt e h.frame (.inr data) _
  have val : view w = a := writeView _ _ _
  have grant0 := (e.writes (c.a.topic i) (.inr data))
  simp [word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive loaded0 val24 grantval24 read8 read312 read288 read296 branch grant0 bits
  let path : List (Fin 97) := [87, 88, 89, 90, 91, 92, 93]
  have run : Located c.base t path ∧ trace t path = (tidyEvents c i ++ clearEvents c i) ∧ (∀ o ∈ (tidyEvents c i ++ clearEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,w,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,grant0,bits]
  let u := roll t path
  have mem : u.mem = w := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,w,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,grant0,bits]
  have eq : (view u.mem) = a := by rw [mem];exact val
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨?_,by rw [mem];exact fr,?_,by rw [eq];exact saved⟩,?_,?_⟩,
    by rw [eq];exact prior⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,w,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,grant0,bits]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,w,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,grant0,bits] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      tidyEvents,clearEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,w,Value.isZero,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val24,grantval24,read8,read312,read288,read296,branch,grant0,bits]

end Libp2p.OnUnsubscribe.X86_64
