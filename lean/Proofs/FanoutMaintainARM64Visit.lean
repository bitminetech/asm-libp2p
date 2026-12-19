import Proofs.FanoutMaintainARM64Address

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem visit (e : Boundary c s) {j : Nat} (h : MarkAt c s t j) (lt : j < limit c.a.q) :
    ∃ u, Segment c.base t (visitEvents c j) u ∧ MarkAt c s u (j+1) := by
  let k := permuted c.a.q j
  let a := c.a.flags k.toNat
  have bound : j < c.a.q.count := Nat.lt_of_lt_of_le lt (limit_bound c.a.q)
  have fit : k.toNat < c.a.q.count := permuted_bound e.geometry.valid lt
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))
  have ok : c.writable a := .inr w
  have read : c.readable a := .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))))
  have below : (word j).toNat < (word (limit c.a.q)).toNat := by
    have := e.geometry.count
    have := limit_bound c.a.q
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show limit c.a.q < 2^64 by omega)]
    exact lt
  have item : t.mem.read32 (c.a.item j) = k := h.data.2.1 _ lt
  let v := t.mem.read64 a ||| 4
  have mark : Marked c.a (j+1) (t.mem.write64 a v).read64 (t.mem.write64 a v).read32 :=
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
  have grant := h.frame.read _ 4 (e.items _ bound)
  have wr := (h.frame).write (a) 8 (e.writes (a) ok)
  have rd := (h.frame).read (a) 8 (e.reads (a) read)
  have before := loaded e h.frame
  have after := loaded e frame
  have scale : BitVec.ofNat 64 j <<< (2 : Nat) = word (4*j) := by
    exact listOffset j
  have addr : c.a.column + k.setWidth 64 * BitVec.ofNat 64 c.a.q.stride = a := lookup _ _
  have idx : c.a.list + word (4*j) = c.a.item j := rfl
  have next := succWord j
  have notDone := Nat.not_le.mpr below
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
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m,v] at before after wr rd grant scale addr idx next notDone item alive aipAt apeers acolumn atransfer alist aindex astride astack astop
  let path : List (Fin 91) := [79, 80, 81, 82, 83, 84, 85, 86, 87]
  have run : Located c.base t path ∧ trace c.base t path = visitEvents c j := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  let u := roll c.base t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem]; exact marked⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop] using h.keep.1,?_⟩
    intro jj lo hi
    have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
    obtain ⟨aa,bb,dd,ff,gg,kk,ll,mm,nn,oo,qq,rr⟩ := exclude jj lo hi
    simpa [u,aa,bb,dd,ff,gg,kk,ll,mm,nn,oo,qq,rr,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop] using h.keep.2 jj lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      visitEvents,m,Nat.not_le.mpr notDone,VarintLength.ARM64.compare_carry,v,extendVal,show c.a.flags (permuted c.a.q j).toNat = a from rfl,
      before,after,wr,rd,grant,scale,addr,idx,next,notDone,item,alive,aipAt,apeers,acolumn,atransfer,alist,aindex,astride,astack,astop]

end Libp2p.FanoutMaintain.ARM64
