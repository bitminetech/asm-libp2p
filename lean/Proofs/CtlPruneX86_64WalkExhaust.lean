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

theorem takeExhaust (e : Boundary rights c s) (h : Tracking c s t pos i (c.base+302))
    (last : i = c.a.q.count) :
    ∃ u, Segment rights c.base t (doneEvents c) u ∧ Looking c s u pos (c.base+441) := by
  have empty : word (c.a.q.count - i) = 0#64 := by simp [last,word]
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have acell := h.cell
  have atopic := h.topic
  have asize := h.size
  have asrc := h.src
  have acount := h.count
  have loaded0 := loaded e h.frame
  have jump63 := e.target 441 (by decide)
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive acell atopic asize asrc acount loaded0 jump63 empty
  let path : List (Fin 103) := [62, 63]
  have run : Located c.base t path ∧ trace t path = (doneEvents c) ∧ (∀ o ∈ (doneEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      doneEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,empty,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,jump63]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      doneEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,empty,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,jump63]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,by rw [mem]; exact h.fresh⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      doneEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,empty,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,jump63]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      doneEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,empty,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,jump63] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,ScoreMeshLeave.X86_64.saved,destination,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      doneEvents,PbNext.X86_64.unequal,PbNext.X86_64.below,PbNext.X86_64.aboveEq,OnStreamClose.X86_64.eqFlag,OnStreamClose.X86_64.logic_e,OnStreamClose.X86_64.logic_ne,empty,Value.uval,Value.isZero,ShellSize.X86_64.trunc_quad,zero,PbNext.X86_64.byteLoad,Value.writeView,
      aipAt,astack,alive,acell,atopic,asize,asrc,acount,loaded0,jump63]

end Libp2p.CtlPrune.X86_64
