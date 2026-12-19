import Proofs.FanoutMaintainARM64Scan

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure DrawAt (c : Call) (s t : State) : Prop extends Held c s t where
  pc : t.pc = c.shuffle
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.base+264
  list : t.readReg64 .x0 = c.a.list
  range : t.readReg64 .x1 = c.rangePtr
  drbg : t.readReg64 .x2 = c.a.drbg
  first : t.mem.read64 c.rangePtr = 0
  size : t.mem.read64 (c.rangePtr+8) = word (pool c.a.q).length

theorem setup (e : Boundary c s) (h : At c s t (c.base+240)) (d : Collected c.a t.mem) :
    ∃ u, Segment c.base t (setupEvents c) u ∧ DrawAt c s u ∧ Collected c.a u.mem := by
  have saved0 := h.saved
  have d0 := d
  have f0 := h.frame
  have w1 : c.localWord (c.frame+80) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  let n1 := poke t.mem (c.frame+80) (0)
  have saved1 : Slots c s (view n1) := by
    unfold n1
    rw [writeView]
    exact saved0.temp e w1 (temp80 c) _
  have d1 : Collected c.a (view n1) :=
    (localUntouched e t.mem w1 _).collected e.geometry d0
  have f1 : Same c s n1 := Same.writeAt e f0 (.inl w1) _
  have w2 : c.localWord (c.frame+88) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  let n2 := poke n1 (c.frame+88) (word (pool c.a.q).length)
  have saved2 : Slots c s (view n2) := by
    unfold n2
    rw [writeView]
    exact saved1.temp e w2 (temp88 c) _
  have d2 : Collected c.a (view n2) :=
    (localUntouched e n1 w2 _).collected e.geometry d1
  have f2 : Same c s n2 := Same.writeAt e f1 (.inl w2) _
  have lo : (view n2).read64 (c.frame+80) = 0 := by
    simp only [writeView,n1,n2]
    rw [(keepStore _ _ (e.isolated _ w2 _ w1 (by simp [BitVec.sub_eq_add_neg])).flip).whole]
    exact RandomBlock.store_load _ _ _
  have hi : (view n2).read64 (c.frame+88) = word (pool c.a.q).length := by
    simp only [writeView,n1,n2]
    exact RandomBlock.store_load _ _ _
  have pc := h.ipAt
  have live := h.live
  have stack := h.stack
  have code := loaded e f0
  have transfer : peek t.mem (c.frame+32) = c.a.transfer := by rw [readView]; exact saved0.transfer
  have list : peek t.mem (c.frame+40) = c.a.list := by rw [readView]; exact saved0.list
  have size : peek t.mem c.a.transfer = word (pool c.a.q).length := by rw [readView]; exact d.count
  have drbg : peek n2 (c.frame+56) = c.a.drbg := by rw [readView]; exact saved2.drbg
  have rd32 := (f0).read (c.frame+32) 8 (e.reads (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have rd40 := (f0).read (c.frame+40) 8 (e.reads (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have rd56 := (f2).read (c.frame+56) 8 (e.reads (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have rdN := (f0).read (c.a.transfer) 8 (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have wr1 := (f0).write (c.frame+80) 8 (e.writes (c.frame+80) (.inl w1))
  have code1 := loaded e f1
  have wr2 := (f0).write (c.frame+88) 8 (e.writes (c.frame+88) (.inl w2))
  have code2 := loaded e f2
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,setupEvents,n1,n2] at pc code live stack transfer list size drbg rd32 rd40 rd56 rdN wr1 code1 wr2 code2 align
  let path : List (Fin 91) := [60, 61, 62, 63, 64, 65]
  have run : Located c.base t path ∧ trace c.base t path = setupEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      setupEvents,n1,n2,
      pc,code,live,stack,transfer,list,size,drbg,rd32,rd40,rd56,rdN,wr1,code1,wr2,code2,align]
  let u := roll c.base t path
  have mem : u.mem = n2 := by simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      setupEvents,n1,n2,
      pc,code,live,stack,transfer,list,size,drbg,rd32,rd40,rd56,rdN,wr1,code1,wr2,code2,align]
  refine ⟨u,run.2 ▸ run.1.run,⟨⟨?_,by rw [mem]; exact f2,?_,by rw [mem]; exact saved2⟩,
    ?_,?_,?_,?_,?_,?_,by rw [mem]; exact lo,by rw [mem]; simpa [Call.rangePtr,BitVec.add_assoc] using hi⟩,by rw [mem]; exact d2⟩
  · exact h.live
  · refine ⟨h.keep.1,?_⟩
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
      setupEvents,n1,n2,
      pc,code,live,stack,transfer,list,size,drbg,rd32,rd40,rd56,rdN,wr1,code1,wr2,code2,align] using h.keep.2 j lo hi
  all_goals simp [u,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      setupEvents,n1,n2,
      pc,code,live,stack,transfer,list,size,drbg,rd32,rd40,rd56,rdN,wr1,code1,wr2,code2,align]

end Libp2p.FanoutMaintain.ARM64
