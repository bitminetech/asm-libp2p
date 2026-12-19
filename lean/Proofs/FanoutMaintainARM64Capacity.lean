import Proofs.FanoutMaintainARM64Rewind
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Capacity (c : Call) (s t : State) : Prop extends At c s t (if (retained c.a.q).length < goal c.a.q then c.base+212 else c.base+352) (goal c.a.q) where
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list
  stop : t.readReg64 .x5 = (word ((retained c.a.q).length))
  amount : t.readReg64 .x6 = (word (goal c.a.q))
  data : Before c.a t.mem

theorem capacity (e : Boundary c s) (h : FullAt c s t) :
    ∃ u, Segment c.base t (capacityEvents c) u ∧ Capacity c s u := by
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
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have degree : peek t.mem (c.frame+72) = word (goal c.a.q) := by
    rw [readView]
    exact h.saved.degree
  have rd72 := (h.frame).read (c.frame+72) 8 (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have left := Nat.mod_eq_of_lt cnt
  have right := Nat.mod_eq_of_lt fits
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at aipAt astack alive apeers acolumn atransfer alist astop loaded0 aligned0 degree rd72
  let path : List (Fin 91) := [50, 51, 52]
  have run : Located c.base t path ∧ trace c.base t path = capacityEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      capacityEvents,left,right,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72]
  let u := roll c.base t path
  have mem : u.mem = t.mem := by
    simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      capacityEvents,left,right,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] <;> split <;> rfl
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact h.frame,?_,by rw [mem];exact h.saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,by rw [mem];exact h.data⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      capacityEvents,left,right,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] <;> split <;> rfl
  · by_cases le : goal c.a.q ≤ (retained c.a.q).length
    · refine ⟨by simpa [u,le,path,trace,Located,roll,
            scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
            State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
            evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
            Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
            kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
            word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
            capacityEvents,left,right,VarintLength.ARM64.compare_carry,
            aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] using h.keep.1,?_⟩
      intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
            j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
            j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f,g,k,l,m,n,o,q,r,le,path,trace,Located,roll,
            scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
            State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
            evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
            Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
            kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
            word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
            capacityEvents,left,right,VarintLength.ARM64.compare_carry,
            aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] using h.keep.2 j lo hi
    · refine ⟨by simpa [u,le,path,trace,Located,roll,
            scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
            State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
            evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
            Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
            kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
            word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
            capacityEvents,left,right,VarintLength.ARM64.compare_carry,
            aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] using h.keep.1,?_⟩
      intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
            j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
            j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f,g,k,l,m,n,o,q,r,le,path,trace,Located,roll,
            scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
            State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
            evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
            Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
            kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
            word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
            capacityEvents,left,right,VarintLength.ARM64.compare_carry,
            aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] using h.keep.2 j lo hi
  all_goals by_cases le : goal c.a.q ≤ (retained c.a.q).length
  all_goals first | simp [u,le,Nat.not_lt.mpr le,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      capacityEvents,left,right,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72] | simp [u,le,Nat.lt_of_not_ge le,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      capacityEvents,left,right,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,loaded0,aligned0,degree,rd72]

end Libp2p.FanoutMaintain.ARM64
