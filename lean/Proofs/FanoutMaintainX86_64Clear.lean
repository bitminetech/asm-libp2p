import Proofs.FanoutMaintainX86_64Reset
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

theorem nextCell (a : Args) (j : Nat) :
    a.flags j + word a.q.stride = a.flags (j+1) := by
  simp only [Args.flags,Candidates.entry,initial,Candidates.word,Nat.mul_succ,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem clearOne (e : Boundary rights c s) {j : Nat} (h : ClearAt c s t j) (lt : j < c.a.q.count) :
    ∃ u, Segment rights c.base t (clearEvents c j) u ∧ ClearAt c s u (j+1) := by
  have nz : word (c.a.q.count-j) ≠ 0#64 := by
    have := e.geometry.count
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    change c.a.q.count-j = 0 at z
    omega
  have down : word (c.a.q.count-j) - 1 = word (c.a.q.count-(j+1)) := by
    apply (BitVec.add_left_inj 1).mp
    rw [BitVec.sub_add_cancel,succWord,show c.a.q.count-(j+1)+1 = c.a.q.count-j by omega]
  let a := c.a.flags j
  let v := (view t.mem).read64 a &&& ~~~4
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,lt,rfl⟩))))
  have read : c.readable a := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,lt,rfl⟩))))))))
  have next : a + word c.a.q.stride = c.a.flags (j+1) := nextCell _ _
  let m := poke t.mem (a) (v)
  have frame : Same c s m := Same.writeAt e h.frame (.inr w) _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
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
  have acursor := h.cursor
  have loaded0 := loaded e h.frame
  have cursor : t.regs.r10 = a := h.cursor
  have rd := (e.reads (a) read)
  have wr := (e.writes (a) (.inr w))
  have after := loaded e frame
  have target := e.target 190 (by decide)
  have back := e.target 166 (by decide)
  have flag : c.a.flags j = a := rfl
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m,v] at aipAt astack alive apeers acolumn atransfer alist astride astop aindex loaded0 nz next down cursor rd wr after target back
  let path : List (Fin 100) := [35, 36, 37, 38, 39, 40, 41, 42]
  have run : Located c.base t path ∧ trace t path = clearEvents c j ∧ (∀ o ∈ clearEvents c j, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearEvents,m,v,flag,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,view,byteView_read64,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,nz,next,down,cursor,rd,wr,after,target,back]
    simpa [view,byteView_read64] using after
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearEvents,m,v,flag,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,view,byteView_read64,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,nz,next,down,cursor,rd,wr,after,target,back]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,by rw [mem];unfold m;rw [writeView];exact h.data.clear e.geometry lt⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearEvents,m,v,flag,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,view,byteView_read64,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,nz,next,down,cursor,rd,wr,after,target,back]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearEvents,m,v,flag,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,view,byteView_read64,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,nz,next,down,cursor,rd,wr,after,target,back] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      clearEvents,m,v,flag,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,ShellSize.X86_64.trunc_quad,view,byteView_read64,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astride,astop,aindex,loaded0,nz,next,down,cursor,rd,wr,after,target,back]

end Libp2p.FanoutMaintain.X86_64
