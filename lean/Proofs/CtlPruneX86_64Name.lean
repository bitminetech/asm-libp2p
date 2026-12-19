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

theorem namePath (e : Boundary rights c s) (h : Advanced c s t pos f)
    (cond1 : (answer c pos).key >>> 3 = 1#64)
    (cond2 : (answer c pos).key &&& 7#64 = 2#64) :
    ∃ u, Segment rights c.base t (nameEvents c) u ∧
      Cursor c s u (pos+(answer c pos).next.toNat) ⟨pos+(answer c pos).value.toNat,(answer c pos).length,f.delay⟩ := by
  have item1 : c.localWord (c.frame+56) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  let a1 := (view t.mem).write64 (c.frame+56) (c.a.cursor pos + (answer c pos).value)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a (view t.mem) a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  have reply1 : Reply c pos a1 := Reply.temp e h.reply item1 (low56 c) _
  let w1 := poke t.mem (c.frame+56) (c.a.cursor pos + (answer c pos).value)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have item2 : c.localWord (c.frame+64) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a2 := a1.write64 (c.frame+64) ((answer c pos).length)
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
  let w2 := poke w1 (c.frame+64) ((answer c pos).length)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have aold := h.old
  have afield := h.field
  have awire := h.wire
  have avalue := h.value
  have loaded0 := loaded e h.frame
  have jump35 := e.target 204 (by decide)
  have jump37 := e.target 66 (by decide)
  have jump42 := e.target 66 (by decide)
  have write1 := (e.writes (c.frame+56) (.inl item1))
  have code1 := loaded e ok1
  have write2 := (e.writes (c.frame+64) (.inl item2))
  have code2 := loaded e ok2
  have val112 := reply1.size
  have eq1 : view w1 = a1 := by simp only [w1,a1,writeView]
  rw [← eq1,← readView] at val112
  have grantval112 := (e.reads (c.frame+112) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,w1,a1,w2,a2,duration,cond1,cond2] at aipAt astack alive aold afield awire avalue loaded0 jump35 jump37 jump42 write1 code1 write2 code2 val112 grantval112
  let path : List (Fin 103) := [34, 35, 36, 37, 38, 39, 40, 41, 42]
  have run : Located c.base t path ∧ trace t path = nameEvents c ∧ (∀ o ∈ nameEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      nameEvents,w1,a1,w2,a2,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,cond1,cond2,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.add_comm (answer c pos).value (c.a.cursor pos),
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump37,jump42,write1,code1,write2,code2,val112,grantval112]
  let u := roll t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      nameEvents,w1,a1,w2,a2,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,cond1,cond2,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.add_comm (answer c pos).value (c.a.cursor pos),
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump37,jump42,write1,code1,write2,code2,val112,grantval112]
  have eq : (view u.mem) = a2 := by
    rw [mem]
    simp only [w1,a1,w2,a2,writeView]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact ok2,?_,by rw [eq]; exact h.saved.topicWords e pos⟩,?_,?_⟩,by rw [eq]; exact still2⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      nameEvents,w1,a1,w2,a2,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,cond1,cond2,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.add_comm (answer c pos).value (c.a.cursor pos),
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump37,jump42,write1,code1,write2,code2,val112,grantval112]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      nameEvents,w1,a1,w2,a2,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,cond1,cond2,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.add_comm (answer c pos).value (c.a.cursor pos),
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump37,jump42,write1,code1,write2,code2,val112,grantval112] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      nameEvents,w1,a1,w2,a2,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,cond1,cond2,duration,ShellSize.X86_64.multiplied,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.add_comm (answer c pos).value (c.a.cursor pos),
      aipAt,astack,alive,aold,afield,awire,avalue,loaded0,jump35,jump37,jump42,write1,code1,write2,code2,val112,grantval112]

end Libp2p.CtlPrune.X86_64
