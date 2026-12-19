import Proofs.CtlPruneARM64Leave

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

structure Returning (c : Call) (s t : State) (pos : Nat) (dest : Word) : Prop extends
    At c s t (c.base+408) pos (fields c.a.q) dest where
  output : Output .arm64 c.a t.mem.read64

theorem protect (e : Boundary c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i) :
    Slots c s (t.mem.write64 (c.a.cell i+16) (deadline c.a.q)) pos (fields c.a.q) (c.a.cell i) := by
  apply h.saved.keep
  intro x k y hy
  exact Except.store _ _ _ _ (fun inc => shield e k hy (.inr ⟨i,found,.inl inc⟩))

theorem longBackoff (e : Boundary c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : ¬ (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment c.base t (timeoutEvents c i) u ∧ Returning c s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.long found test
  have num : (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have val32 := h.saved.cells
  have grantval32 := (h.frame).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have val16 := h.saved.request
  have grantval16 := (h.frame).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have val72 := h.saved.delay
  have grantval72 := (h.frame).read (c.frame+72) 8 (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have readnow := (h.frame).read (c.a.request+32) 8 (e.reads (c.a.request+32) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have valnow := h.data.1
  have readback := (h.frame).read (c.a.cell i+16) 8 (e.reads (c.a.cell i+16) (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inr rfl)))⟩)))))))
  have valback := (h.data.2 i hi).2.2.2
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,deadline] at aipAt astack alive loaded0 aligned0 val32 grantval32 val16 grantval16 val72 grantval72 readnow valnow readback valback test num
  let path : List (Fin 105) := [93, 94, 95, 96, 97, 98, 99, 100]
  have run : Located c.base t path ∧ trace c.base t path = (timeoutEvents c i) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num]
  let u := roll c.base t path
  have mem : u.mem = t.mem := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num]
  have frame : Same c s u.mem := by rw [mem];exact h.frame
  have eq : u.mem = t.mem := by rw [mem]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,frame,?_,by rw [eq];exact h.saved⟩,?_,?_⟩,
    by rw [eq];exact out⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num] using h.keep.1,?_,?_⟩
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
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,test,num]

theorem shortBackoff (e : Boundary c s) (h : Waiting c s t pos i)
    (found : CtlPrune.target c.a.q = some i)
    (test : (c.a.q.row i).backoff < deadline c.a.q) :
    ∃ u, Segment c.base t (timeoutEvents c i ++ extendEvents c i) u ∧ Returning c s u pos (c.a.cell i) := by
  have hi := targetBound _ found
  have out := h.data.short e.geometry found test
  have num : ¬ (deadline c.a.q).toNat ≤ (c.a.q.row i).backoff.toNat := by
    rw [BitVec.lt_def] at test
    omega
  have aipAt := h.ipAt
  have astack := h.stack
  have alive := h.live
  have loaded0 := loaded e h.frame
  have aligned0 := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have val32 := h.saved.cells
  have grantval32 := (h.frame).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have val16 := h.saved.request
  have grantval16 := (h.frame).read (c.frame+16) 8 (e.reads (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have val72 := h.saved.delay
  have grantval72 := (h.frame).read (c.frame+72) 8 (e.reads (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have readnow := (h.frame).read (c.a.request+32) 8 (e.reads (c.a.request+32) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have valnow := h.data.1
  have readback := (h.frame).read (c.a.cell i+16) 8 (e.reads (c.a.cell i+16) (.inr (.inr (.inr (.inr (.inr (.inr ⟨i,hi,(.inr (.inr (.inr rfl)))⟩)))))))
  have valback := (h.data.2 i hi).2.2.2
  have writable := (h.frame).write (c.a.cell i+16) 8 (e.writes (c.a.cell i+16) (.inr ⟨i,found,rfl⟩))
  have carry : ¬(c.a.q.now.toNat + (fields c.a.q).delay.toNat) % 18446744073709551616 ≤ (c.a.q.row i).backoff.toNat := by simpa [deadline] using num
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,deadline] at aipAt astack alive loaded0 aligned0 val32 grantval32 val16 grantval16 val72 grantval72 readnow valnow readback valback writable test num
  let path : List (Fin 105) := [93, 94, 95, 96, 97, 98, 99, 100, 101]
  have run : Located c.base t path ∧ trace c.base t path = (timeoutEvents c i ++ extendEvents c i) := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num]
  let u := roll c.base t path
  have mem : u.mem = poke t.mem (c.a.cell i+16) (deadline c.a.q) := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num]
  have frame : Same c s u.mem := by rw [mem];exact Same.writeAt e h.frame (.inr ⟨i,found,rfl⟩) _
  have eq : u.mem = t.mem.write64 (c.a.cell i+16) (deadline c.a.q) := by
    rw [mem]
    exact writeView _ _ _
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨⟨?_,frame,?_,by rw [eq];exact protect e h found⟩,?_,?_⟩,
    by rw [eq];exact out⟩⟩
  · simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num] using h.keep.1,?_,?_⟩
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
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num] using h.keep.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num] using h.keep.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      carry,timeoutEvents,extendEvents,deadline,num,test,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,
      aipAt,astack,alive,loaded0,aligned0,val32,grantval32,val16,grantval16,val72,grantval72,readnow,valnow,readback,valback,writable,test,num]


end Libp2p.CtlPrune.ARM64
