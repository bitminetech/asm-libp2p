import Proofs.FanoutMaintainExpired
import Proofs.FanoutMaintainARM64Active
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem expire (e : Boundary c s) (h : Entered c s t) (old : expired c.a.q) :
    ∃ u, Segment c.base t (expireEvents c ++ if release c.a.q then releaseEvents c else []) u ∧ Filtered c s u := by
  have pc := h.ipAt
  rw [if_pos old] at pc
  have w : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have top : c.a.edit c.a.topic := .inl rfl
  have loc : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have degree : goal c.a.q = 0 := if_pos old
  let m1 := poke t.mem c.a.transfer 0
  let m := poke m1 (c.frame+72) 0
  have f1 : Same c s m1 := Same.writeAt e h.frame (.inr w) _
  have frame : Same c s m := Same.writeAt e f1 (.inl loc) _
  have saved : Slots c s (view m) (goal c.a.q) := by
    unfold m m1
    rw [writeView,writeView,degree]
    exact ((h.saved.edit e w 0).adjust e 0)
  have state : Stale c.a (view m) := by
    unfold m m1
    rw [writeView,writeView]
    exact stale e.geometry h.fresh old fun y hy => e.stackApart y (e.slot _ loc _ hy)
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have atransfer := h.transfer
  have atopic := h.topic
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have flags : peek m (c.a.topic+8) = c.a.q.flags := by
    rw [readView]
    exact state.flags
  have rd8 := (frame).read (c.a.topic+8) 8 (e.reads (c.a.topic+8) (.inr (.inr (.inr (.inr (.inl rfl))))))
  have peers : peek m (c.a.topic+312) = c.a.q.peers := by
    rw [readView]
    exact state.peers
  have rd312 := (frame).read (c.a.topic+312) 8 (e.reads (c.a.topic+312) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have mesh : peek m (c.a.topic+288) = c.a.q.mesh := by
    rw [readView]
    exact state.mesh
  have rd288 := (frame).read (c.a.topic+288) 8 (e.reads (c.a.topic+288) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have wr0 := (h.frame).write (c.a.transfer) 8 (e.writes (c.a.transfer) (.inr w))
  have wr1 := (f1).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl loc))
  have wr2 := (frame).write (c.a.topic) 8 (e.writes (c.a.topic) (.inr top))
  have loaded1 := loaded e f1
  have loaded2 := loaded e frame
  by_cases free : release c.a.q
  · rw [if_pos free]
    have data := state.data
    rw [if_pos free] at data
    unfold release at free
    let n := poke m c.a.topic 0
    have finalFrame : Same c s n := Same.writeAt e frame (.inr top) _
    have finalSlots : Slots c s (view n) (goal c.a.q) := by
      unfold n
      rw [writeView]
      exact saved.edit e top _
    have finalData : Pending c.a (view n) := by
      unfold n
      rw [writeView]
      exact data
    have loaded3 := loaded e finalFrame
    simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m,m1,n] at aipAt astack alive atransfer atopic loaded0 aligned0 flags rd8 peers rd312 mesh rd288 wr0 wr1 wr2 loaded1 loaded2 loaded3
    let path : List (Fin 91) := [14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    have run : Located c.base t path ∧ trace c.base t path = (expireEvents c ++ releaseEvents c) := by
      simp [path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3]
    let u := roll c.base t path
    have mem : u.mem = n := by simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3]
    refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact finalFrame,?_,by rw [mem]; exact finalSlots⟩,?_,?_⟩,
      by rw [mem]; exact finalData⟩⟩
    · simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3]
    · refine ⟨by simpa [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3] using h.keep.1,?_⟩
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
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3] using h.keep.2 j lo hi
    all_goals simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,n,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2,loaded3]
  · rw [if_neg free,List.append_nil]
    have data := state.data
    rw [if_neg free] at data
    change c.a.q.flags ||| c.a.q.peers ||| c.a.q.mesh ≠ 0#64 at free
    simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m,m1] at aipAt astack alive atransfer atopic loaded0 aligned0 flags rd8 peers rd312 mesh rd288 wr0 wr1 wr2 loaded1 loaded2
    let path : List (Fin 91) := [14, 15, 16, 17, 18, 19, 20, 21]
    have run : Located c.base t path ∧ trace c.base t path = expireEvents c := by
      simp [path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2]
    let u := roll c.base t path
    have mem : u.mem = m := by simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2]
    refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact saved⟩,?_,?_⟩,
      by rw [mem]; exact data⟩⟩
    · simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2]
    · refine ⟨by simpa [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2] using h.keep.1,?_⟩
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
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2] using h.keep.2 j lo hi
    all_goals simp [u,path,trace,Located,roll,
        scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
        evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
        kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
        word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
        expireEvents,releaseEvents,free,m,m1,-BitVec.or_eq_zero_iff,
        aipAt,astack,alive,atransfer,atopic,loaded0,aligned0,flags,rd8,peers,rd312,mesh,rd288,wr0,wr1,wr2,loaded1,loaded2]

end Libp2p.FanoutMaintain.ARM64
