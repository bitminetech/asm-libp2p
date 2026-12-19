import Proofs.CtlPruneX86_64Tracking

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i j : Nat}

theorem takeLaunch (e : Boundary rights c s) (h : Looking c s t pos (c.base+260))
    (valid : usable c.a.q) :
    ∃ u, Segment rights c.base t (limitEvents c ++ startEvents c) u ∧ Tracking c s u pos 0 (c.base+302) := by
  have len  : ¬257 ≤ (fields c.a.q).size.toNat := by unfold usable at valid; omega
  have num  : (fields c.a.q).size.toNat < 257 := by omega
  have wide  : (fields c.a.q).size < 257#64 := by rw [BitVec.lt_def]; exact num
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val64 := h.saved.size
  rw [← readView] at val64
  have grantval64 := (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have val56 := h.saved.start valid
  rw [← readView] at val56
  have grantval56 := (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have val16 := h.saved.request
  rw [← readView] at val16
  have grantval16 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have readcount := (e.reads (c.a.request+16) (.inr (.inr (.inr (.inl rfl)))))
  have valcount := h.fresh.header.2.2.1
  rw [← readView] at valcount
  have val24 := h.saved.topics
  rw [← readView] at val24
  have grantval24 := (e.reads (c.frame+24) (.inl (.inr (.inl rfl))))
  have val32 := h.saved.cells
  rw [← readView] at val32
  have grantval32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have jump56 := e.target 441 (by decide)
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive loaded0 val64 grantval64 val56 grantval56 val16 grantval16 readcount valcount val24 grantval24 val32 grantval32 jump56 len num wide
  let path : List (Fin 103) := [54, 55, 56, 57, 58, 59, 60, 61]
  have run : Located c.base t path ∧ trace t path = (limitEvents c ++ startEvents c) ∧ (∀ o ∈ (limitEvents c ++ startEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      limitEvents,startEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,len,num,wide,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.cell,Args.topic,Nat.not_le.mpr num,
      aipAt,astack,alive,loaded0,val64,grantval64,val56,grantval56,val16,grantval16,readcount,valcount,val24,grantval24,val32,grantval32,jump56]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      limitEvents,startEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,len,num,wide,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.cell,Args.topic,Nat.not_le.mpr num,
      aipAt,astack,alive,loaded0,val64,grantval64,val56,grantval56,val16,grantval16,readcount,valcount,val24,grantval24,val32,grantval32,jump56]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh⟩,?_,?_,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      limitEvents,startEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,len,num,wide,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.cell,Args.topic,Nat.not_le.mpr num,
      aipAt,astack,alive,loaded0,val64,grantval64,val56,grantval56,val16,grantval16,readcount,valcount,val24,grantval24,val32,grantval32,jump56]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      limitEvents,startEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,len,num,wide,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.cell,Args.topic,Nat.not_le.mpr num,
      aipAt,astack,alive,loaded0,val64,grantval64,val56,grantval56,val16,grantval16,readcount,valcount,val24,grantval24,val32,grantval32,jump56] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      limitEvents,startEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,len,num,wide,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.cell,Args.topic,Nat.not_le.mpr num,
      aipAt,astack,alive,loaded0,val64,grantval64,val56,grantval56,val16,grantval16,readcount,valcount,val24,grantval24,val32,grantval32,jump56]

end Libp2p.CtlPrune.X86_64
