import Models.CtlPruneX86_64Cases
import Proofs.CtlPruneX86_64Advance

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem badDelayPath (e : Boundary rights c s) (h : Advanced c s t pos f)
    (_cond1 : ¬ ((answer c pos).key >>> 3 = 1#64))
    (cond3 : (answer c pos).key >>> 3 = 3#64)
    (cond4 : ¬ ((answer c pos).key &&& 7#64 = 0#64)) :
    ∃ u, Segment rights c.base t (badDelayEvents c) u ∧
      Cursor c s u (pos+(answer c pos).next.toNat) f := by
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have aold := h.old
  have afield := h.field
  have awire := h.wire
  have avalue := h.value
  have loaded0 := loaded e h.frame
  have jump35 := e.target 204 (by decide)
  have jump44 := e.target 66 (by decide)
  have jump46 := e.target 66 (by decide)
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive aold afield awire avalue loaded0 jump35 jump44 jump46
  let path : List (Fin 103) := [34, 35, 43, 44, 45, 46]
  have run : Located c.base t path ∧ trace t path = badDelayEvents c ∧ (∀ o ∈ badDelayEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      badDelayEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      badDelayEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      badDelayEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      badDelayEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      badDelayEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46]

end Libp2p.CtlPrune.X86_64
