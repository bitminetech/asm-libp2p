import Proofs.CtlPruneARM64Update

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

structure Advanced (c : Call) (s t : State) (pos : Nat) (f : Fields) : Prop extends
    At c s t (c.base+144) (pos+(answer c pos).next.toNat) f where
  fresh : Inputs c.a t.mem.read64 t.mem.read8
  reply : Reply c pos t.mem
  old : t.readReg64 .x4 = c.a.cursor pos
  field : t.readReg64 .x5 = (answer c pos).key >>> 3
  wire : t.readReg64 .x6 = (answer c pos).key &&& 7
  value : t.readReg64 .x7 = (answer c pos).value

theorem advance (e : Boundary c s) (h : Checked c s t pos f)
    (found : (answer c pos).found = 1)
    (bound : pos+(answer c pos).next.toNat ≤ c.a.q.input.length) :
    ∃ u, Segment c.base t (advanceEvents c) u ∧ Advanced c s u pos f := by
  have pc := h.ipAt
  rw [if_pos found] at pc
  have item1 : c.localWord (c.frame+40) := (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  let a1 := t.mem.write64 (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  have still1 : Inputs c.a a1.read64 a1.read8 :=
    (show Untouched c.a t.mem a1 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item1 _ hx) hy)).inputs e.geometry h.fresh
  have reply1 : Reply c pos a1 := Reply.temp e h.reply item1 (low40 c) _
  let w1 := poke t.mem (c.frame+40) (c.a.cursor pos + (answer c pos).next)
  have ok1 : Same c s w1 := Same.writeAt e h.frame (.inl item1) _
  have item2 : c.localWord (c.frame+48) := (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let a2 := a1.write64 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  have still2 : Inputs c.a a2.read64 a2.read8 :=
    (show Untouched c.a a1 a2 from fun y hy =>
      Except.store _ _ _ y (fun hx => e.stackApart y (e.slot _ item2 _ hx) hy)).inputs e.geometry still1
  have reply2 : Reply c pos a2 := Reply.temp e reply1 item2 (low48 c) _
  let w2 := poke w1 (c.frame+48) (word (c.a.q.input.length-pos) - (answer c pos).next)
  have ok2 : Same c s w2 := Same.writeAt e ok1 (.inl item2) _
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have val40 := h.saved.cursor
  have grantval40 := (h.frame).read (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have val48 := h.saved.left
  have grantval48 := (h.frame).read (c.frame+48) 8 (e.reads (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have val120 := h.reply.step
  have grantval120 := (h.frame).read (c.frame+120) 8 (e.reads (c.frame+120) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))))))))
  have write1 := (h.frame).write (c.frame+40) 8 (e.writes (c.frame+40) (.inl item1))
  have code1 := loaded e ok1
  have write2 := (ok1).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl item2))
  have code2 := loaded e ok2
  have val88 := reply2.field
  have grantval88 := (ok2).read (c.frame+88) 8 (e.reads (c.frame+88) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))
  have val96 := reply2.wire
  have grantval96 := (ok2).read (c.frame+96) 8 (e.reads (c.frame+96) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))))
  have val104 := reply2.value
  have grantval104 := (ok2).read (c.frame+104) 8 (e.reads (c.frame+104) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))))))
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,w1,w2,a1,a2,view] at aipAt astack alive loaded0 aligned0 val40 grantval40 val48 grantval48 val120 grantval120 write1 code1 write2 code2 val88 grantval88 val96 grantval96 val104 grantval104
  let path : List (Fin 105) := [26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
  have run : Located c.base t path ∧ trace c.base t path = advanceEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  let u := roll c.base t path
  have mem : u.mem = w2 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  have eq : u.mem = a2 := by
    rw [mem]
    simp only [w1,a1,w2,a2,writeView,poke]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact ok2,?_,
    by rw [eq]; exact h.saved.moveWords e bound⟩,?_,?_⟩,
    by rw [eq]; exact still2,by rw [eq]; exact reply2,?_,?_,?_,?_⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104] using h.keep.1,?_,?_⟩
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
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      advanceEvents,w1,w2,a1,a2,view,
      aipAt,astack,alive,loaded0,aligned0,val40,grantval40,val48,grantval48,val120,grantval120,write1,code1,write2,code2,val88,grantval88,val96,grantval96,val104,grantval104]

end Libp2p.CtlPrune.ARM64
