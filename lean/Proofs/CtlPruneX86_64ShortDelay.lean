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

theorem shortDelayPath (e : Boundary rights c s) (h : Advanced c s t pos f)
    (_cond1 : ¬ ((answer c pos).key >>> 3 = 1#64))
    (cond3 : (answer c pos).key >>> 3 = 3#64)
    (cond4 : (answer c pos).key &&& 7#64 = 0#64)
    (cond5 : (answer c pos).value < 86400#64) :
    ∃ u, Segment rights c.base t (shortDelayEvents c) u ∧
      Cursor c s u (pos+(answer c pos).next.toNat) {f with delay := duration (answer c pos).value} := by
  have item1 : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  let a1 := (view t.mem).write64 (c.frame+72) (duration (answer c pos).value)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view t.mem) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let w1 := poke t.mem (c.frame+72) (duration (answer c pos).value)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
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
  have jump48 := e.target 239 (by decide)
  have jump53 := e.target 66 (by decide)
  have write1 := (e.writes (c.frame+72) (.inl item1))
  have code1 := loaded e ok1
  have t5 : ¬ 86400 ≤ (answer c pos).value.toNat := by
    have limits := cond5; rw [BitVec.lt_def] at limits; simp at limits; omega
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,w1,a1,duration,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega] at aipAt astack alive aold afield awire avalue loaded0 jump35 jump44 jump46 jump48 jump53 write1 code1
  let path : List (Fin 103) := [34, 35, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53]
  have run : Located c.base t path ∧ trace t path = shortDelayEvents c ∧ (∀ o ∈ shortDelayEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortDelayEvents,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46,jump48,jump53,write1,code1]
  let u := roll t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortDelayEvents,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46,jump48,jump53,write1,code1]
  have eq : (view u.mem) = a1 := by
    rw [mem]
    simp only [w1,a1,writeView]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact ok1,?_,by rw [eq]; exact h.saved.delayWords e pos⟩,?_,?_⟩,by rw [eq]; exact still1⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortDelayEvents,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46,jump48,jump53,write1,code1]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortDelayEvents,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46,jump48,jump53,write1,code1] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      shortDelayEvents,w1,a1,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,_cond1,cond3,cond4,cond5,t5,show (answer c pos).value.toNat < 86400 by omega,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump44,jump46,jump48,jump53,write1,code1]

end Libp2p.CtlPrune.X86_64
