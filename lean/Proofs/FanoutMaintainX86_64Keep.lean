import Proofs.FanoutMaintainX86_64Address
import Proofs.FanoutMaintainRebuild

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


structure KeepAt (c : Call) (s t : Cpu) (j : Nat) : Prop extends At c s t (c.base+192) (goal c.a.q) where
  peers : t.regs.rdi = c.a.peers
  column : t.regs.rsi = c.a.column
  transfer : t.regs.rdx = c.a.transfer
  list : t.regs.rcx = c.a.list
  stride : t.regs.r8 = (word (c.a.q.stride))
  stop : t.regs.r9 = (word ((retained c.a.q).length))
  index : t.regs.rax = (word (j))
  data : Rebuild c.a (keptAt c.a.q j) (view t.mem)

theorem visitKept (e : Boundary rights c s) {j : Nat} (h : KeepAt c s t j) (lt : j < (retained c.a.q).length) :
    ∃ u, Segment rights c.base t (keepEvents c j) u ∧ KeepAt c s u (j+1) := by
  let k := survivor c.a.q j
  let a := c.a.flags k.toNat
  have bound : j < c.a.q.count := Nat.lt_of_lt_of_le lt (retained_bound c.a.q)
  have fit : k.toNat < c.a.q.count := kept_bound e.geometry.valid lt
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))
  have ok : c.writable a := .inr w
  have read : c.readable a := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,fit,rfl⟩)))))))
  have below : (word j).toNat < (word ((retained c.a.q).length)).toNat := by
    have := e.geometry.count
    have := retained_bound c.a.q
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (retained c.a.q).length < 2^64 by omega)]
    exact lt
  have item : (view t.mem).read32 (c.a.item j) = k := h.data.item lt
  let v := (view t.mem).read64 a ||| 4
  have mark := h.data.keep e.geometry lt
  let m := poke t.mem a v
  have frame : Same c s m := Same.writeAt e h.frame ok _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have marked : Rebuild c.a (keptAt c.a.q (j+1)) (view m) := by
    unfold m
    rw [writeView]; exact mark
  have grant := e.items _ bound
  have wr := (e.writes (a) ok)
  have rd := (e.reads (a) read)
  have before := loaded e h.frame
  have after := loaded e frame
  have scale : BitVec.ofNat 64 j * 4 = word (4*j) := by
    rw [← listOffset]; rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  have addr : c.a.column + k.setWidth 64 * BitVec.ofNat 64 c.a.q.stride = a := lookup _ _
  have idx : c.a.list + word (4*j) = c.a.item j := rfl
  have next := succWord j
  have notDone := Nat.not_le.mpr below
  have loadItem := itemRead t _ _ item
  have out : t.mem.readSize .q a ||| 4 = v := by unfold v;rw [← readView]; rfl
  have ax : k.setWidth 64 * BitVec.ofNat 64 c.a.q.stride + c.a.column = a := (BitVec.add_comm _ _).trans addr
  have dest := e.target 192 (by decide)
  have outPC := e.target 224 (by decide)
  have alive := h.live
  have aipAt := h.ipAt
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have aindex := h.index
  have astride := h.stride
  have astack := h.stack
  have astop := h.stop
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m] at before after wr rd grant scale addr idx next notDone loadItem dest out outPC ax alive aipAt apeers acolumn atransfer alist aindex astride astack astop
  let path : List (Fin 100) := [44, 45, 46, 47, 48, 49, 50, 51, 52, 53]
  have run : Located c.base t path ∧ trace t path = keepEvents c j ∧ (∀ o ∈ keepEvents c j, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      keepEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags ((retained c.a.q)[j]?.getD 0).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
    exact ⟨rfl,rd,wr⟩
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      keepEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags ((retained c.a.q)[j]?.getD 0).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem]; exact marked⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      keepEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags ((retained c.a.q)[j]?.getD 0).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      keepEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags ((retained c.a.q)[j]?.getD 0).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      keepEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags ((retained c.a.q)[j]?.getD 0).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]

end Libp2p.FanoutMaintain.X86_64
