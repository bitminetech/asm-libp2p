import Proofs.FanoutMaintainX86_64Address

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem visit (e : Boundary rights c s) {j : Nat} (h : MarkAt c s t j) (lt : j < limit c.a.q) :
    ∃ u, Segment rights c.base t (visitEvents c j) u ∧ MarkAt c s u (j+1) := by
  let k := permuted c.a.q j
  let a := c.a.flags k.toNat
  have bound : j < c.a.q.count := Nat.lt_of_lt_of_le lt (limit_bound c.a.q)
  have fit : k.toNat < c.a.q.count := permuted_bound e.geometry.valid lt
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))
  have ok : c.writable a := .inr w
  have read : c.readable a := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_,fit,rfl⟩)))))))
  have below : (word j).toNat < (word (limit c.a.q)).toNat := by
    have := e.geometry.count
    have := limit_bound c.a.q
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show limit c.a.q < 2^64 by omega)]
    exact lt
  have item : (view t.mem).read32 (c.a.item j) = k := h.data.2.1 _ lt
  let v := (view t.mem).read64 a ||| 4
  have mark : Marked c.a (j+1) ((view t.mem).write64 a v).read64 ((view t.mem).write64 a v).read32 :=
    h.data.advance e.geometry lt (RandomBlock.store_load _ _ _) (storePatch _ _ _)
  let m := poke t.mem a v
  have frame : Same c s m := Same.writeAt e h.frame ok _
  have saved : Slots c s (view m) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have marked : Marked c.a (j+1) (view m).read64 (view m).read32 := by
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
  have dest := e.target 382 (by decide)
  have outPC := e.target 414 (by decide)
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
  let path : List (Fin 100) := [87, 88, 89, 90, 91, 92, 93, 94, 95, 96]
  have run : Located c.base t path ∧ trace t path = visitEvents c j ∧ (∀ o ∈ visitEvents c j, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      visitEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      visitEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem]; exact marked⟩⟩
  · simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      visitEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      visitEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      visitEvents,m,Nat.not_le.mpr notDone,carry,Value.uval,ShellSize.X86_64.multiplied,Regs.get,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,loadItem,dest,out,outPC,ax,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]

end Libp2p.FanoutMaintain.X86_64
