import Proofs.FanoutMaintainX86_64Clear
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def clearEventsTo (c : Call) (n : Nat) := (List.range n).flatMap (clearEvents c)

theorem clearWalk (e : Boundary rights c s) (h : ClearAt c s t 0) (n : Nat) (hn : n ≤ c.a.q.count) :
    ∃ u, Segment rights c.base t (clearEventsTo c n) u ∧ ClearAt c s u n := by
  induction n with
  | zero => exact ⟨t,.stop _,h⟩
  | succ n ih =>
    obtain ⟨u,ran,arrive⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨v,step,next⟩ := clearOne e arrive hn
    refine ⟨v,?_,next⟩
    simpa [clearEventsTo,List.range_succ] using ran.append step

theorem rewind (e : Boundary rights c s) (h : ClearAt c s t c.a.q.count) :
    ∃ u, Segment rights c.base t (clearedEvents c ++ rewindEvents c) u ∧ KeepAt c s u 0 := by
  have data := h.data
  rw [cleared_complete] at data
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astride := h.stride
  have astop := h.stop
  have aindex := h.index
  have loaded0 := loaded e h.frame
  have target := e.target 190 (by decide)
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive apeers acolumn atransfer alist astride astop aindex loaded0 target
  let path : List (Fin 100) := [35, 36, 43]
  have run : Located c.base t path ∧ trace t path = (clearedEvents c ++ rewindEvents c) ∧ (∀ o ∈ (clearedEvents c ++ rewindEvents c), permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearedEvents,rewindEvents,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,zero,Regs.get,Value.writeView,Value.trunc,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,target]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearedEvents,rewindEvents,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,zero,Regs.get,Value.writeView,Value.trunc,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,target]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact data⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearedEvents,rewindEvents,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,zero,Regs.get,Value.writeView,Value.trunc,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,target]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearedEvents,rewindEvents,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,zero,Regs.get,Value.writeView,Value.trunc,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,target] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearedEvents,rewindEvents,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,zero,Regs.get,Value.writeView,Value.trunc,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,target]

end Libp2p.FanoutMaintain.X86_64
