import Proofs.FanoutMaintainX86_64Rewind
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

structure Capacity (c : Call) (s t : Cpu) : Prop extends At c s t (if (retained c.a.q).length < goal c.a.q then c.base+238 else c.base+414) (goal c.a.q) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  stop : t.regs.r9 = (word ((retained c.a.q).length))
  amount : t.regs.rax = (word (goal c.a.q))
  data : Before c.a (view t.mem)

theorem capacity (e : Boundary rights c s) (h : FullAt c s t) :
    ∃ u, Segment rights c.base t (capacityEvents c) u ∧ Capacity c s u := by
  have fits : goal c.a.q < 2^64 := by
    have := e.geometry.degree
    unfold goal
    split <;> omega
  have cnt : (retained c.a.q).length < 2^64 := by
    have := retained_bound c.a.q
    have := e.geometry.count
    omega
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astop := h.stop
  have loaded0 := loaded e h.frame
  have degree : peek t.mem (c.frame+56) = word (goal c.a.q) := by
    rw [readView]
    exact h.saved.degree
  have rd56 := (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have target := e.target 414 (by decide)
  have left := Nat.mod_eq_of_lt cnt
  have right := Nat.mod_eq_of_lt fits
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret] at aipAt astack alive apeers acolumn atransfer alist astop loaded0 degree rd56 target
  let path : List (Fin 100) := [54, 55, 56]
  have run : Located c.base t path ∧ trace t path = capacityEvents c ∧ (∀ o ∈ capacityEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target]
  let u := roll t path
  have mem : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target] <;> split <;> rfl
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,by rw [mem];exact h.data⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target] <;> split <;> rfl
  · by_cases le : goal c.a.q ≤ (retained c.a.q).length <;>
      simpa [u,le,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target] using h.keep
  all_goals by_cases le : goal c.a.q ≤ (retained c.a.q).length
  all_goals first | simp [u,le,Nat.not_lt.mpr le,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target] | simp [u,le,Nat.lt_of_not_ge le,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      capacityEvents,left,right,carry,Value.uval,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,degree,rd56,target]

end Libp2p.FanoutMaintain.X86_64
