import Proofs.FanoutListARM64Scan
import Proofs.FanoutListARM64Enter

namespace Libp2p.FanoutList.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem choose (e : Boundary c s) (h : Entered c s t) (empty : c.a.q.previous = 0) :
    ∃ u, Segment c.base t (chooseEvents c) u ∧ ScanAt c s u (c.base+56) ∧ Choosing c.a u.mem := by
  have pc := h.ipAt
  rw [if_pos empty] at pc
  have w : c.a.edit (c.a.transfer+16) := .inr (.inr (.inr (.inl rfl)))
  let m := poke t.mem (c.a.transfer+16) 0
  have frame : Same c s m := Same.writeAt e h.frame (.inr w) 0
  have slots : Slots c s (view m) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have pre : Choosing c.a (view m) := by
    unfold m
    rw [writeView]
    exact h.fresh.choose e.geometry
  have code := loaded e h.frame
  have next := loaded e frame
  have live := h.live
  have stack := h.stack
  have addr := h.transfer
  have writeNeed := (h.frame).write (c.a.transfer+16) 8 (e.writes (c.a.transfer+16) (.inr w))
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,chooseEvents,m] at pc code next live stack addr writeNeed
  let path : List (Fin 49) := [12, 13]
  have run : Located c.base t path ∧ trace c.base t path = chooseEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m,
      pc,code,next,live,stack,addr,writeNeed]
  let u := roll c.base t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m,
      pc,code,next,live,stack,addr,writeNeed]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem]; exact frame,?_,by rw [mem]; exact slots⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩,by rw [mem]; exact pre⟩
  · exact h.live
  · refine ⟨h.keep.1,?_⟩
    intro j lo hi
    have ne : j ≠ 30#5 := by intro eq; subst j; contradiction
    have old := h.keep.2 j lo hi
    simpa [u,ne,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m,
      pc,code,next,live,stack,addr,writeNeed] using old
  all_goals first | exact h.peers | exact h.column | exact h.transfer | exact h.list |
    simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      chooseEvents,m,
      pc,code,next,live,stack,addr,writeNeed]

theorem collect (e : Boundary c s) (h : Entered c s t) (empty : c.a.q.previous = 0) :
    ∃ u v, Segment c.base t (chooseEvents c) u ∧ ScanRun c (c.base+56) (initial c.a.q) u v ∧
      At c s v (c.base+56) ∧ Collected c.a v.mem := by
  obtain ⟨u,ran,entry,pre⟩ := choose e h empty
  obtain ⟨v,scan,atV,_,away,count,items⟩ :=
    invokeScan e entry (.inl rfl) (.inl rfl) pre.inputs pre.transfer
  exact ⟨u,v,ran,scan,atV,pre.scanned e.geometry away count items⟩

end Libp2p.FanoutList.ARM64
