import Proofs.FanoutMaintainARM64Capacity
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem choose (e : Boundary c s) (h : Capacity c s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u, Segment c.base t (chooseEvents c) u ∧ ScanAt c s u (c.base+240) ∧
      Choosing c.a u.mem := by
  have pc := h.ipAt
  rw [if_pos need] at pc
  have loc : c.localWord (c.frame+72) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have w2 : c.a.edit c.a.transfer := .inr (.inr (.inl rfl))
  have w3 : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  have w4 : c.a.edit (c.a.transfer+24) := .inr (.inr (.inr (.inr (.inl rfl))))
  have minus := deficitWord c.a.q need
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have astop := h.stop
  have aamount := h.amount
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  let m1 := poke t.mem (c.frame+72) (word (deficit c.a.q))
  have f1 : Same c s m1 := Same.writeAt e h.frame (.inl loc) _
  have s1 : Slots c s (view m1) := by
    unfold m1
    rw [writeView]
    exact h.saved.adjust e (deficit c.a.q)
  have wr1 := (h.frame).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl loc))
  have code1 := loaded e f1
  let m2 := poke m1 (c.a.transfer) (word c.a.q.count)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inr w2) _
  have s2 : Slots c s (view m2) := by
    unfold m2
    rw [writeView]
    exact s1.edit e w2 _
  have wr2 := (f1).write (c.a.transfer) 8 (e.writes (c.a.transfer) (.inr w2))
  have code2 := loaded e f2
  let m3 := poke m2 (c.a.transfer+16) (0)
  have f3 : Same c s m3 := Same.writeAt e f2 (.inr w3) _
  have s3 : Slots c s (view m3) := by
    unfold m3
    rw [writeView]
    exact s2.edit e w3 _
  have wr3 := (f2).write (c.a.transfer+16) 8 (e.writes (c.a.transfer+16) (.inr w3))
  let m4 := poke m3 (c.a.transfer+24) (4)
  have f4 : Same c s m4 := Same.writeAt e f3 (.inr w4) _
  have s4 : Slots c s (view m4) := by
    unfold m4
    rw [writeView]
    exact s3.edit e w4 _
  have wr4 := (f2).write (c.a.transfer+24) 8 (e.writes (c.a.transfer+24) (.inr w4))
  have code4 := loaded e f4
  have count : peek m1 (c.frame+64) = word c.a.q.count := by
    rw [readView]
    exact s1.count
  have rd64 := (f1).read (c.frame+64) 8 (e.reads (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have d1 : Before c.a (view m1) :=
    (localUntouched e t.mem loc _).before e.geometry h.data
  have d4 : Choosing c.a (view m4) := by
    simp only [m4,m3,m2,writeView]
    exact Before.choose e.geometry d1
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m1,m2,m3,m4] at aipAt astack alive apeers acolumn atransfer alist astop aamount loaded0 aligned0 wr1 code1 wr2 code2 wr3 wr4 code4 count rd64 minus
  let path : List (Fin 91) := [53, 54, 55, 56, 57, 58, 59]
  have run : Located c.base t path ∧ trace c.base t path = chooseEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m1,m2,m3,m4,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,aligned0,wr1,code1,wr2,code2,wr3,wr4,code4,count,rd64,minus]
  let u := roll c.base t path
  have mem : u.mem = m4 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m1,m2,m3,m4,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,aligned0,wr1,code1,wr2,code2,wr3,wr4,code4,count,rd64,minus]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨h.live,by rw [mem];exact f4,?_,
    by rw [mem];exact s4⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    by rw [mem];exact d4⟩
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m1,m2,m3,m4,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,aligned0,wr1,code1,wr2,code2,wr3,wr4,code4,count,rd64,minus] using h.keep.1,?_⟩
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
      chooseEvents,m1,m2,m3,m4,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,aligned0,wr1,code1,wr2,code2,wr3,wr4,code4,count,rd64,minus] using h.keep.2 j lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m1,m2,m3,m4,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,astop,aamount,loaded0,aligned0,wr1,code1,wr2,code2,wr3,wr4,code4,count,rd64,minus]

theorem collect (e : Boundary c s) (h : Capacity c s t)
    (need : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, Segment c.base t (chooseEvents c) u ∧ ScanRun c (c.base+240) (initial c.a.q) u v ∧
      At c s v (c.base+240) ∧ Collected c.a v.mem := by
  obtain ⟨u,step,atU,data⟩ := choose e h need
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inl rfl) (.inl rfl) data.inputs data.transfer
  exact ⟨u,v,step,run,atV,data.scanned e.geometry away count contents⟩

end Libp2p.FanoutMaintain.ARM64
