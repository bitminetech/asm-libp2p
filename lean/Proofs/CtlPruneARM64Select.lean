import Proofs.CtlPruneARM64Search
import Proofs.CtlPruneRemoval
import Proofs.MeshRemoveARM64Equal

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

structure Selected (c : Call) (s t : State) (pos i : Nat) : Prop extends
    At c s t (if joined (c.a.q.row i) then c.base+356 else c.base+372)
      pos (fields c.a.q) (c.a.cell i) where
  fresh : Inputs c.a t.mem.read64 t.mem.read8
  cell : t.readReg64 .x0 = c.a.cell i
  topic : t.readReg64 .x1 = c.a.topic i

structure Waiting (c : Call) (s t : State) (pos i : Nat) : Prop extends
    At c s t (c.base+372) pos (fields c.a.q) (c.a.cell i) where
  data : Staged .arm64 c.a t.mem

structure Removing (c : Call) (s t : State) (pos i : Nat) : Prop extends
    Held c s t pos (fields c.a.q) (c.a.cell i) where
  pc : t.pc = c.remove
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.base+372
  cell : t.readReg64 .x0 = c.a.cell i
  topic : t.readReg64 .x1 = c.a.topic i
  clock : t.readReg64 .x2 = c.a.request+32
  scoring : t.readReg64 .x3 = c.a.request+40
  fresh : Inputs c.a t.mem.read64 t.mem.read8

theorem bypass (h : Selected c s t pos i) (found : CtlPrune.target c.a.q = some i)
    (skip : ¬joined (c.a.q.row i)) : Waiting c s t pos i := by
  have here := h.toAt
  rw [if_neg skip] at here
  exact ⟨here,noRemoval h.fresh found skip⟩

theorem selectRow (e : Boundary c s) (h : LocatedRow c s t pos (some i))
    (found : CtlPrune.target c.a.q = some i) :
    ∃ u, Segment c.base t (selectEvents c i) u ∧ Selected c s u pos i := by
  have hi := targetBound _ found
  obtain ⟨cell,topic⟩ := h.placed i rfl
  have pc : t.pc = c.base+340 := h.ipAt
  have item1 : c.localWord (c.frame+32) := (.inr (.inr (.inr (.inr (.inl rfl)))))
  let a1 := t.mem.write64 (c.frame+32) (c.a.cell i)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a t.mem a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  let w1 := poke t.mem (c.frame+32) (c.a.cell i)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have write1 := (h.frame).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl item1))
  have code1 := loaded e ok1
  have readcell := (ok1).read (c.a.cell i) 8 (e.reads (c.a.cell i) (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inl rfl)))⟩)))))))
  have bits := (still1.records i hi).fields.member
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,a1] at aipAt astack alive loaded0 aligned0 cell topic write1 code1 readcell bits
  let path : List (Fin 105) := [85, 86, 87, 88]
  have run : Located c.base t path ∧ trace c.base t path = selectEvents c i := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits]
  let u := roll c.base t path
  have mem : u.mem = w1 := by by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits]
  have eq : u.mem = a1 := by
    rw [mem]
    simp only [w1,a1,writeView,poke]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact ok1,?_,by rw [eq]; exact h.saved.selectWords e i⟩,
    ?_,?_⟩,by rw [eq];exact still1,?_,?_⟩⟩
  · by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits]
  · refine ⟨by by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simpa [u,linked,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simpa [u,linked,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits] using h.keep.2.1 j lo hi
    · intro j h0 h1
      by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simpa [u,linked,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits] using h.keep.2.2 j h0 h1
  all_goals by_cases linked : (c.a.q.row i).mesh.departure.member &&& 2#64 = 0#64 <;> simp [u,linked,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      selectEvents,joined,ScoreMeshLeave.joined,w1,a1,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,cell,topic,write1,code1,readcell,bits]

end Libp2p.CtlPrune.ARM64
