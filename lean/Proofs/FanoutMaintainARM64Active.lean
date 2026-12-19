import Proofs.FanoutMaintainARM64Reset
import Proofs.FanoutMaintainARM64Enter
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem beginIntake (e : Boundary c s) (h : Entered c s t) (now : ¬expired c.a.q) :
    ∃ u, Segment c.base t (intakeEvents c) u ∧ ScanAt c s u (c.base+100) c.a.q.degree ∧
      Inputs c.a u.mem.read64 u.mem.read32 u.mem.read8 := by
  have pc := h.ipAt
  rw [if_neg now] at pc
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29] at aipAt astack alive apeers acolumn atransfer alist loaded0 aligned0
  let path : List (Fin 91) := [24]
  have run : Located c.base t path ∧ trace c.base t path = intakeEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      intakeEvents,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,aligned0]
  let u := roll c.base t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      intakeEvents,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,aligned0]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨h.live,by rw [mem];exact h.frame,?_,
    by rw [mem];exact h.saved⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    by rw [mem];exact h.fresh⟩
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      intakeEvents,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,aligned0] using h.keep.1,?_⟩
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
      intakeEvents,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,aligned0] using h.keep.2 j lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      intakeEvents,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,aligned0]

theorem filterLive (e : Boundary c s) (h : Entered c s t) (now : ¬expired c.a.q) :
    ∃ u v, Segment c.base t (intakeEvents c) u ∧ ScanRun c (c.base+100) (intake c.a.q) u v ∧
      Filtered c s v := by
  obtain ⟨u,entry,atU,data⟩ := beginIntake e h now
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inr rfl) (.inr rfl) data.peers data.header.1
  exact ⟨u,v,entry,run,by
    constructor
    · simpa only [goal,if_neg now] using atV
    · exact Pending.active e.geometry data now away count contents⟩

end Libp2p.FanoutMaintain.ARM64
