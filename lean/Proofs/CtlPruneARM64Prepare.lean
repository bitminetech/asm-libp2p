import Proofs.CtlPruneARM64Enter

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

structure Ready (c : Call) (s t : State) (pos : Nat) (f : Fields) : Prop extends Held c s t pos f where
  pc : t.pc = c.decoder
  sp : t.sp = c.frame
  link : t.readReg64 .lr = c.base+92
  src : t.readReg64 .x0 = c.a.chunk pos
  io : t.readReg64 .x1 = c.io
  fresh : Inputs c.a t.mem.read64 t.mem.read8
  offset : t.mem.read64 c.io = word (next c.a.q pos).offset
  length : t.mem.read64 (c.io+8) = word (c.a.q.input.length-pos)

theorem prepareScan (e : Boundary c s) (h : Cursor c s t pos f) :
    ∃ u, Segment c.base t (prepareEvents c) u ∧ Ready c s u pos f := by
  have item0 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have item1 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  let a0 := t.mem.write64 (c.frame+80) (word (next c.a.q pos).offset)
  have kept0 : Slots c s a0 pos f :=
    Slots.temp (x:=c.frame+80) e h.saved item0 (temp80 c) _
  have still0 : Inputs c.a a0.read64 a0.read8 :=
    (show Untouched c.a t.mem a0 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item0 _ hx) hy)).inputs e.geometry h.fresh
  let a1 := a0.write64 (c.frame+88) (word (c.a.q.input.length-pos))
  have kept1 : Slots c s a1 pos f :=
    Slots.temp (x:=c.frame+88) e kept0 item1 (temp88 c) _
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a a0 a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry still0
  have word0 : a1.read64 (c.frame+80) = word (next c.a.q pos).offset := by
    rw [show a1.read64 (c.frame+80) = a0.read64 (c.frame+80) from (keepStore _ _ (e.isolated _ item1 _ item0 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have word1 : a1.read64 (c.frame+88) = word (c.a.q.input.length-pos) := by
    exact RandomBlock.store_load _ _ _
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have cur := h.saved.cursor
  have sz := h.saved.left
  have low := cursorOffset e.geometry pos
  have high := cursorChunk e.geometry pos
  have read40 := (h.frame).read (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have read48 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have write0 := (h.frame).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl item0))
  let w0 := poke t.mem (c.frame+80) (word (next c.a.q pos).offset)
  have ok0 : Same c s w0 := Same.writeAt e h.frame (.inl item0) _
  have code0 := loaded e ok0
  have write1 := (ok0).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl item1))
  let w1 := poke w0 (c.frame+88) (word (c.a.q.input.length-pos))
  have ok1 : Same c s w1 := Same.writeAt e ok0 (.inl item1) _
  have code1 := loaded e ok1
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,prepareEvents,w0,w1] at aipAt astack alive loaded0 aligned0 cur sz low high read40 read48 write0 code0 write1 code1
  let path : List (Fin 105) := [15, 16, 17, 18, 19, 20, 21, 22]
  have run : Located c.base t path ∧ trace c.base t path = prepareEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1]
  let u := roll c.base t path
  have mem : u.mem = w1 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1]
  have eq : u.mem = a1 := by
    rw [mem]
    simp only [prepareEvents,w0,w1,a0,a1,writeView,view,poke]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem]; exact ok1,?_,by rw [eq]; exact kept1⟩,
    ?_,?_,?_,?_,?_,by rw [eq]; exact still1,by rw [eq]; exact word0,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1] using h.keep.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1] using h.keep.2.2 j h0 h1
  all_goals first
    | (rw [eq,Call.io,BitVec.add_assoc]; exact word1)
    | simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      prepareEvents,w0,w1,
      aipAt,astack,alive,loaded0,aligned0,cur,sz,low,high,read40,read48,write0,code0,write1,code1]

end Libp2p.CtlPrune.ARM64
