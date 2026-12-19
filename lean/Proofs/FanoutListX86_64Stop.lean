import Proofs.FanoutListX86_64Visit

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure ReportAt (c : Call) (s t : Cpu) : Prop extends At c s t (c.base+219) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  data : Ready c.a (view t.mem)

theorem bypass (h : Entered c s t) (old : c.a.q.previous ≠ 0) : ReportAt c s t := by
  refine ⟨⟨h.toHeld,?_,h.stack⟩,h.peers,h.column,h.transfer,h.list,h.fresh.saved old⟩
  simpa only [if_neg old] using h.ipAt

theorem walk (e : Boundary rights c s) (h : MarkAt c s t 0) (n : Nat) (hn : n ≤ limit c.a.q) :
    ∃ u, Segment rights c.base t (walkEvents c n) u ∧ MarkAt c s u n := by
  induction n with
  | zero => exact ⟨t,.stop _,h⟩
  | succ n ih =>
    obtain ⟨u,ran,arrive⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨v,step,next⟩ := visit e arrive hn
    refine ⟨v,?_,next⟩
    simpa [walkEvents,List.range_succ] using ran.append step

theorem stop (e : Boundary rights c s) (h : MarkAt c s t (limit c.a.q)) (empty : c.a.q.previous = 0) :
    ∃ u, Segment rights c.base t (stopEvents c) u ∧ ReportAt c s u := by
  have ready := h.data.ready empty
  have code := loaded e h.frame
  have alive := h.live
  have aipAt := h.ipAt
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have aindex := h.index
  have astack := h.stack
  have astop := h.stop
  have exit := e.target 219 (by decide)
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at code alive aipAt apeers acolumn atransfer alist aindex astack astop exit
  let path : List (Fin 57) := [39, 40]
  have run : Located c.base t path ∧ trace t path = stopEvents c ∧ (∀ o ∈ stopEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      stopEvents,carry,Value.uval,
      code,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astack,astop,exit]
  let u := roll t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      stopEvents,carry,Value.uval,
      code,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astack,astop,exit]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact h.frame,?_,by rw [mem]; exact h.saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,by rw [mem]; exact ready⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      stopEvents,carry,Value.uval,
      code,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astack,astop,exit]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      stopEvents,carry,Value.uval,
      code,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astack,astop,exit] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      stopEvents,carry,Value.uval,
      code,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astack,astop,exit]

end Libp2p.FanoutList.X86_64
