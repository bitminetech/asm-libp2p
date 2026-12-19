import Proofs.OnStreamCloseX86_64Ready
import Proofs.PbNextX86_64Invariant
import Proofs.OnUnsubscribeX86_64Tracking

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

theorem takeInspect (e : Boundary rights c s) (h : Tracking c s t i (c.base+41))
    (hi : i < c.a.q.count)
    (used : (c.a.q.topic i).used ≠ 0#64)
    (sz : (c.a.q.topic i).name.length = c.a.q.name.length) :
    ∃ u, Segment rights c.base t (doneEvents c ++ usedEvents c i ++ sizeEvents c i ++ matchStartEvents c) u ∧ Comparing c s u i 0 := by
  have more := countDown e.geometry hi
  have sameSize := congrArg word sz
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have asize := h.size
  have asrc := h.src
  have acount := h.count
  have loaded0 := loaded e h.frame
  have readused := (e.reads (c.a.topic i) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inl rfl)⟩))))))
  have valused := h.fresh.used i hi
  rw [← readView] at valused
  have readsize := (e.reads (c.a.topic i+16) (.inr (.inr (.inr (.inr (.inl ⟨i,hi,(.inr (.inl rfl))⟩))))))
  have valsize := h.fresh.sizes i hi used
  rw [← readView] at valsize
  have jump9 := e.target 434 (by decide)
  have jump12 := e.target 99 (by decide)
  have jump15 := e.target 99 (by decide)
  simp [Args.cursor,word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive acell atopic asize asrc acount loaded0 readused valused readsize valsize jump9 jump12 jump15 more used sameSize
  let path : List (Fin 97) := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]
  have run : Located c.base t path ∧ trace t path = (doneEvents c ++ usedEvents c i ++ sizeEvents c i ++ matchStartEvents c) ∧ (∀ o ∈ (doneEvents c ++ usedEvents c i ++ sizeEvents c i ++ matchStartEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      doneEvents,usedEvents,sizeEvents,matchStartEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,more,used,sameSize,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,readused,valused,readsize,valsize,jump9,jump12,jump15]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      doneEvents,usedEvents,sizeEvents,matchStartEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,more,used,sameSize,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,readused,valused,readsize,valsize,jump9,jump12,jump15]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh,by rw [mem]; exact h.untouched⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      doneEvents,usedEvents,sizeEvents,matchStartEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,more,used,sameSize,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,readused,valused,readsize,valsize,jump9,jump12,jump15]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      doneEvents,usedEvents,sizeEvents,matchStartEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,more,used,sameSize,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,readused,valused,readsize,valsize,jump9,jump12,jump15] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      doneEvents,usedEvents,sizeEvents,matchStartEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,more,used,sameSize,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,readused,valused,readsize,valsize,jump9,jump12,jump15]

end Libp2p.OnUnsubscribe.X86_64
