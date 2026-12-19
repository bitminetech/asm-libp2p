import Proofs.FanoutMaintainARM64Select

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure MarkAt (c : Call) (s t : State) (j : Nat) : Prop extends At c s t (c.base+316) where
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list
  stride : t.readReg64 .x6 = (word (c.a.q.stride))
  stop : t.readReg64 .x5 = (word (limit c.a.q))
  index : t.readReg64 .x7 = (word (j))
  data : Marked c.a j t.mem.read64 t.mem.read32

theorem resume (e : Boundary c s) (h : Selected c s t) :
    ∃ u, Segment c.base t (resumeEvents c) u ∧ MarkAt c s u 0 := by
  have w : c.a.edit (c.a.topic+296) := .inr (.inl rfl)
  have ok : c.writable (c.a.topic+296) := .inr w
  have mark := h.drawn.mark e.geometry
  have stride := (keepStore t.mem (sizeAfter c.a.q)
    (e.geometry.transferTopic.flip.left (i := 296) (k := 8) (by decide))).part (i := 8) (k := 8) (by decide)
  have stride := stride.whole.trans h.drawn.stride
  have prev : peek t.mem (c.a.topic+296) = word (retained c.a.q).length := by
    rw [readView]
    exact h.drawn.size
  have getPrev := (h.frame).read (c.a.topic+296) 8 (e.reads (c.a.topic+296) (.inr (.inr (.inl rfl))))
  let m := poke t.mem (c.a.topic+296) (sizeAfter c.a.q)
  have frame : Same c s m := Same.writeAt e h.frame ok _
  have saved : Slots c s (view m) := by
    unfold m
    rw [writeView]
    exact h.saved.edit e w _
  have marked : Marked c.a 0 (view m).read64 (view m).read32 := by
    unfold m
    rw [writeView]
    exact mark
  have step : peek m (c.a.transfer+8) = word c.a.q.stride := by
    rw [readView]
    unfold m; rw [writeView]; exact stride
  have writeOk := (h.frame).write (c.a.topic+296) 8 (e.writes (c.a.topic+296) ok)
  have readOk := (frame).read (c.a.transfer+8) 8 (e.reads (c.a.transfer+8) (.inr (.inl (.inr (.inl rfl)))))
  have before := loaded e h.frame
  have after := loaded e frame
  have alive := h.live
  have aipAt := h.ipAt
  have atopic := h.topic
  have alimit := h.limit
  have atransfer := h.transfer
  have alist := h.list
  have apeers := h.peers
  have acolumn := h.column
  have astack := h.stack
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,m,sizeAfter] at prev getPrev before after step writeOk readOk alive aipAt atopic alimit atransfer alist apeers acolumn astack
  let path : List (Fin 91) := [74, 75, 76, 77, 78]
  have run : Located c.base t path ∧ trace c.base t path = resumeEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resumeEvents,m,sizeAfter,prev,getPrev,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]
  let u := roll c.base t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resumeEvents,m,sizeAfter,prev,getPrev,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact frame,?_,by rw [mem];exact saved⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact marked⟩⟩
  · exact h.live
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resumeEvents,m,sizeAfter,prev,getPrev,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack] using h.keep.1,?_⟩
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
      resumeEvents,m,sizeAfter,prev,getPrev,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack] using h.keep.2 j lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      resumeEvents,m,sizeAfter,prev,getPrev,
      before,after,step,writeOk,readOk,alive,aipAt,atopic,alimit,atransfer,alist,apeers,acolumn,astack]

theorem startMark (e : Boundary c s) (h : DrawAt c s t) (d : Collected c.a t.mem)
    (empty : (retained c.a.q).length < goal c.a.q) :
    ∃ u v, DrawRun c t u ∧ Segment c.base u (drawEvents c) v ∧ MarkAt c s v 0 := by
  obtain ⟨u,run,atU,data,len⟩ := invokeDraw e h d empty
  obtain ⟨w,first,sel⟩ := selectLimit e atU data len
  obtain ⟨v,last,mark⟩ := resume e sel
  exact ⟨u,v,run,first.append last,mark⟩

end Libp2p.FanoutMaintain.ARM64
