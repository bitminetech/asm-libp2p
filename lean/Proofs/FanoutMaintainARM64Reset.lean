import Proofs.FanoutMaintainARM64Full
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Filtered (c : Call) (s t : State) : Prop extends At c s t (c.base+100) (goal c.a.q) where
  data : Pending c.a t.mem

structure ClearAt (c : Call) (s t : State) (j : Nat) : Prop extends At c s t (c.base+132) (goal c.a.q) where
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list
  stride : t.readReg64 .x6 = (word (c.a.q.stride))
  stop : t.readReg64 .x5 = (word ((retained c.a.q).length))
  index : t.readReg64 .x7 = (word (c.a.q.count-j))
  cursor : t.readReg64 .x8 = (c.a.flags j)
  data : Rebuild c.a (clearedAt c.a.q j) t.mem

theorem reset (e : Boundary c s) (h : Filtered c s t) :
    ∃ u, Segment c.base t (resetEvents c) u ∧ ClearAt c s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have data := Pending.reset e.geometry h.data
  let m := poke t.mem (c.a.topic+296) (word (retained c.a.q).length)
  have frame : Same c s m := Same.writeAt e h.frame (.inr w) _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have peers : peek t.mem (c.frame+16) = c.a.peers := by
    rw [readView]
    exact h.saved.peers
  have rd16 := (h.frame).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have column : peek t.mem (c.frame+24) = c.a.column := by
    rw [readView]
    exact h.saved.column
  have rd24 := (h.frame).read (c.frame+24) 8 (e.reads (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have transfer : peek t.mem (c.frame+32) = c.a.transfer := by
    rw [readView]
    exact h.saved.transfer
  have rd32 := (h.frame).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have list : peek t.mem (c.frame+40) = c.a.list := by
    rw [readView]
    exact h.saved.list
  have rd40 := (h.frame).read (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have topic : peek t.mem (c.frame+48) = c.a.topic := by
    rw [readView]
    exact h.saved.topic
  have rd48 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have count : peek m (c.frame+64) = word c.a.q.count := by
    rw [readView]
    exact saved.count
  have rd64 := (frame).read (c.frame+64) 8 (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have survivorsCount : peek t.mem c.a.transfer = word (retained c.a.q).length := by
    rw [readView]
    exact h.data.count
  have stride : peek m (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]
    unfold m
    rw [writeView]
    exact data.stride
  have wr := (h.frame).write (c.a.topic+296) 8 (e.writes (c.a.topic+296) (.inr w))
  have rd := (h.frame).read (c.a.transfer) 8 (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have st := (frame).read (c.a.transfer+8) 8 (e.reads (c.a.transfer+8) (.inr (.inl (.inr (.inl rfl)))))
  have after := loaded e frame
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m] at aipAt astack alive loaded0 aligned0 peers rd16 column rd24 transfer rd32 list rd40 topic rd48 count rd64 survivorsCount stride wr rd st after
  let path : List (Fin 91) := [25, 26, 27, 28, 29, 30, 31, 32]
  have run : Located c.base t path ∧ trace c.base t path = resetEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after]
  let u := roll c.base t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact data⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after] using h.keep.1,?_⟩
    intro j lo hi
    have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
    obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
    simpa [u,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after] using h.keep.2 j lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resetEvents,m,Args.flags,Candidates.entry,
      aipAt,astack,alive,loaded0,aligned0,peers,rd16,column,rd24,transfer,rd32,list,rd40,topic,rd48,count,rd64,survivorsCount,stride,wr,rd,st,after]

end Libp2p.FanoutMaintain.ARM64
