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

theorem takeLaunch (e : Boundary rights c s) (h : Starting c s t)
     :
    ∃ u, Segment rights c.base t (startEvents c) u ∧ Tracking c s u 0 (c.base+41) := by
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have aeventPtr := h.eventPtr
  have astatePtr := h.statePtr
  have loaded0 := loaded e h.frame
  have readsize := (e.reads (c.a.input+16) (.inr (.inl rfl)))
  have valsize := h.fresh.size
  rw [← readView] at valsize
  have readcount := (e.reads (c.a.state+1352) (.inr (.inr (.inl rfl))))
  have valcount := h.fresh.count
  rw [← readView] at valcount
  have readtable := (e.reads (c.a.state+1344) (.inr (.inr (.inr (.inl rfl)))))
  have valtable := h.fresh.table
  rw [← readView] at valtable
  simp [Args.cursor,word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive aeventPtr astatePtr loaded0 readsize valsize readcount valcount readtable valtable
  let path : List (Fin 97) := [3, 4, 5, 6, 7]
  have run : Located c.base t path ∧ trace t path = (startEvents c) ∧ (∀ o ∈ (startEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.topics,Args.topic,Args.source,
      aipAt,astack,alive,aeventPtr,astatePtr,loaded0,readsize,valsize,readcount,valcount,readtable,valtable]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.topics,Args.topic,Args.source,
      aipAt,astack,alive,aeventPtr,astatePtr,loaded0,readsize,valsize,readcount,valcount,readtable,valtable]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh,by rw [mem]; exact h.untouched⟩,?_,?_,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.topics,Args.topic,Args.source,
      aipAt,astack,alive,aeventPtr,astatePtr,loaded0,readsize,valsize,readcount,valcount,readtable,valtable]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.topics,Args.topic,Args.source,
      aipAt,astack,alive,aeventPtr,astatePtr,loaded0,readsize,valsize,readcount,valcount,readtable,valtable] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      startEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,Args.topics,Args.topic,Args.source,
      aipAt,astack,alive,aeventPtr,astatePtr,loaded0,readsize,valsize,readcount,valcount,readtable,valtable]

end Libp2p.OnUnsubscribe.X86_64
