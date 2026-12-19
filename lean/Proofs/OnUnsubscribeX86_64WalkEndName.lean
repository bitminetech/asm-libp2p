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

theorem takeEndName (e : Boundary rights c s) (h : Comparing c s t i j)
    (last : j = c.a.q.name.length) :
    ∃ u, Segment rights c.base t (matchedEvents c) u ∧ Tracking c s u i (c.base+116) := by
  have finish := congrArg word last
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have asize := h.size
  have asrc := h.src
  have acount := h.count
  have atext := h.text
  have aindex := h.index
  have loaded0 := loaded e h.frame
  have jump19 := e.target 116 (by decide)
  simp [Args.cursor,word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret] at aipAt astack alive acell atopic asize asrc acount atext aindex loaded0 jump19 finish
  let path : List (Fin 97) := [18, 19]
  have run : Located c.base t path ∧ trace t path = (matchedEvents c) ∧ (∀ o ∈ (matchedEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      matchedEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,finish,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,jump19]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      matchedEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,finish,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,jump19]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh,by rw [mem]; exact h.untouched⟩,?_,?_,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      matchedEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,finish,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,jump19]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      matchedEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,finish,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,jump19] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.prune,Call.remove,Call.announce,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,read,write,ret,
      matchedEvents,Args.cursor,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,finish,show Value.trunc .d 0#64 = 0#64 from rfl,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,atext,aindex,loaded0,jump19]

end Libp2p.OnUnsubscribe.X86_64
