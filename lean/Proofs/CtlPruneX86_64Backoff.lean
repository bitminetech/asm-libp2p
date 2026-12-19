import Proofs.CtlPruneX86_64Leave

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

structure Returning (c : Call) (s t : Cpu) (pos : Nat) (dest : Word) : Prop extends
    At c s t (c.base+441) pos (fields c.a.q) dest where
  output : Output .x86_64 c.a (view t.mem).read64

theorem protect (e : Boundary rights c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i) :
    Slots c s ((view t.mem).write64 (c.a.cell i+16) (deadline c.a.q)) pos (fields c.a.q) (c.a.cell i) := by
  apply h.saved.keep
  intro x k y hy
  exact Except.store _ _ _ _ (fun inc => shield e k hy (.inr ⟨i,found,.inl inc⟩))

theorem longBackoff (e : Boundary rights c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : ¬ (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment rights c.base t (timeoutEvents c i) u ∧ Returning c s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.long found test
  have num : (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val32 := h.saved.cells
  rw [← readView] at val32
  have grantval32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have val16 := h.saved.request
  rw [← readView] at val16
  have grantval16 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have val72 := h.saved.delay
  rw [← readView] at val72
  have grantval72 := (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have readnow := (e.reads (c.a.request+32) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have valnow := h.data.1
  rw [← readView] at valnow
  have readback := (e.reads (c.a.cell i+16) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr rfl)))⟩))))))))
  have valback := (h.data.2 i hi).2.2.2
  rw [← readView] at valback
  have jump := e.target 441 (by decide)
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,deadline] at aipAt astack alive loaded0 val32 grantval32 val16 grantval16 val72 grantval72 readnow valnow readback valback jump test num
  let path : List (Fin 103) := [92, 93, 94, 95, 96, 97, 98]
  have run : Located c.base t path ∧ trace t path = (timeoutEvents c i) ∧ (∀ o ∈ (timeoutEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,test,num]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,test,num]
  have frame : Same c s u.mem := by rw [mem];exact h.frame
  have eq : (view u.mem) = (view t.mem) := by rw [mem]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,frame,?_,by rw [eq];exact h.saved⟩,?_,?_⟩,
    by rw [eq];exact out⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,test,num]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,test,num] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,test,num]

theorem shortBackoff (e : Boundary rights c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment rights c.base t (timeoutEvents c i ++ extendEvents c i) u ∧ Returning c s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.short e.geometry found test
  have num : ¬ (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have val32 := h.saved.cells
  rw [← readView] at val32
  have grantval32 := (e.reads (c.frame+32) (.inl (.inr (.inr (.inl rfl)))))
  have val16 := h.saved.request
  rw [← readView] at val16
  have grantval16 := (e.reads (c.frame+16) (.inl (.inl rfl)))
  have val72 := h.saved.delay
  rw [← readView] at val72
  have grantval72 := (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have readnow := (e.reads (c.a.request+32) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have valnow := h.data.1
  rw [← readView] at valnow
  have readback := (e.reads (c.a.cell i+16) (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inr (.inr rfl)))⟩))))))))
  have valback := (h.data.2 i hi).2.2.2
  rw [← readView] at valback
  have jump := e.target 441 (by decide)
  have writable := (e.writes (c.a.cell i+16) (.inr ⟨i,found,rfl⟩))
  have carry : ¬(c.a.q.now.toNat + (fields c.a.q).delay.toNat) % 18446744073709551616 ≤ (c.a.q.row i).backoff.toNat := by simpa [deadline] using num
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,deadline] at aipAt astack alive loaded0 val32 grantval32 val16 grantval16 val72 grantval72 readnow valnow readback valback jump writable test num
  let path : List (Fin 103) := [92, 93, 94, 95, 96, 97, 98, 99]
  have run : Located c.base t path ∧ trace t path = (timeoutEvents c i ++ extendEvents c i) ∧ (∀ o ∈ (timeoutEvents c i ++ extendEvents c i), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      carry,timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,writable,test,num]
  let u := roll t path
  have mem : u.mem = poke t.mem (c.a.cell i+16) (deadline c.a.q) := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      carry,timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,writable,test,num]
  have frame : Same c s u.mem := by rw [mem];exact Same.writeAt e h.frame (.inr ⟨i,found,rfl⟩) _
  have eq : (view u.mem) = (view t.mem).write64 (c.a.cell i+16) (deadline c.a.q) := by
    rw [mem]
    exact writeView _ _ _
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,frame,?_,by rw [eq];exact protect e h found⟩,?_,?_⟩,
    by rw [eq];exact out⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      carry,timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,writable,test,num]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      carry,timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,writable,test,num] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      carry,timeoutEvents,extendEvents,deadline,num,test,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,Value.uval,ShellSize.X86_64.trunc_quad,
      aipAt,astack,alive,loaded0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,jump,writable,test,num]


end Libp2p.CtlPrune.X86_64
