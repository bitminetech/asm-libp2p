import Proofs.FanoutMaintainARM64Full
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Entered (c : Call) (s t : State) : Prop extends At c s t (if expired c.a.q then c.base+56 else c.base+96) c.a.q.degree where
  peers : t.readReg64 .x0 = c.a.peers
  column : t.readReg64 .x1 = c.a.column
  transfer : t.readReg64 .x2 = c.a.transfer
  list : t.readReg64 .x3 = c.a.list
  topic : t.readReg64 .x4 = c.a.topic
  fresh : Inputs c.a t.mem.read64 t.mem.read32 t.mem.read8

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ Entered c s t := by
  have hstart := e.start
  have hlive := e.live
  have hpeers := e.peers
  have hcolumn := e.column
  have htransfer := e.transfer
  have hlist := e.list
  have htopic := e.topic
  have hdrbg := e.drbg
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have halignment := e.alignment
  have haligned := e.aligned
  have align := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have aligned := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have w0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have w1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have i1 := loaded e (safe1 e)
  have w2 := (safe1 e).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have w3 := (safe1 e).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have i3 := loaded e (safe3 e)
  have w4 := (safe3 e).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have w5 := (safe3 e).write (c.frame+40) 8 (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have i5 := loaded e (safe5 e)
  have w6 := (safe5 e).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have w7 := (safe5 e).write (c.frame+56) 8 (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have i7 := loaded e (safe7 e)
  have w8 := (safe7 e).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have w9 := (safe7 e).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  have i9 := loaded e (safe9 e)
  have r0 := (safe7 e).read (c.a.transfer) 8 (e.reads (c.a.transfer) (.inr (.inl (.inl rfl))))
  have v0 : peek (spill7 c s) (c.a.transfer) = word c.a.q.count := by
    rw [readView]
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (Unchanged.whole (fun _ y => keep _ (y.within (by decide)))).trans e.inputs.header.1.1
  have r48 := (safe7 e).read (c.a.transfer+48) 8 (e.reads (c.a.transfer+48) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have v48 : peek (spill7 c s) (c.a.transfer+48) = word c.a.q.degree := by
    rw [readView]
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 48) (by decide)).whole.trans e.inputs.header.2.1
  have r40 := (safe9 e).read (c.a.transfer+40) 8 (e.reads (c.a.transfer+40) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have v40 : peek (spill9 c s) (c.a.transfer+40) = c.a.q.now := by
    rw [readView]
    have keep := (intact9 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 40) (by decide)).whole.trans e.inputs.header.1.2.2.2.2.2
  have r56 := (safe9 e).read (c.a.transfer+56) 8 (e.reads (c.a.transfer+56) (.inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  have v56 : peek (spill9 c s) (c.a.transfer+56) = c.a.q.ttl := by
    rw [readView]
    have keep := (intact9 e).buffer (p := c.a.transfer) (n := 64) (by simp [Args.buffers])
    exact (keep.part (i := 56) (by decide)).whole.trans e.inputs.header.2.2
  have readLast := (safe9 e).read (c.a.topic+304) 8 (e.reads (c.a.topic+304) (.inr (.inr (.inr (.inl rfl)))))
  have prev : peek (spill9 c s) (c.a.topic+304) = c.a.q.last := by
    rw [readView]
    exact ((intact9 e).inputs e.geometry e.inputs).topic.2.2.2.1
  have slots : Slots c s (view (spill9 c s)) c.a.q.degree := by
    simp only [spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,writeView]
    exact savedWords e _
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9] at hstart hlive hpeers hcolumn htransfer hlist htopic hdrbg hsp hlink hcode halignment haligned align aligned w0 w1 i1 w2 w3 i3 w4 w5 i5 w6 w7 i7 w8 w9 i9 r0 v0 r48 v48 r40 v40 r56 v56 readLast prev
  let path : List (Fin 91) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  have run : Located c.base s path ∧ trace c.base s path = leadEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev]
  let t := roll c.base s path
  have mem : t.mem = spill9 c s := by
    simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
  refine ⟨t,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem];exact safe9 e,?_,by rw [mem];exact slots⟩,?_,?_⟩,
    ?_,?_,?_,?_,?_,by rw [mem];exact (intact9 e).inputs e.geometry e.inputs⟩⟩
  · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
  · constructor
    · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]
    · intro j hj up
      have exclude : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat < 29 →
          k ≠ 6#5 ∧ k ≠ 7#5 ∧ k ≠ 29#5 := by decide
      obtain ⟨a,b,d⟩ := exclude j hj up
      simp [t,a,b,d,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> first | rfl | split <;> simp [a,b,d]
  · have br : expired c.a.q ↔ ¬ (c.a.q.now-c.a.q.last).toNat ≤ c.a.q.ttl.toNat :=
      Nat.not_le.symm
    simp [t,br,ite_not,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> rename_i test <;> simp [test]
  all_goals simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,VarintLength.ARM64.compare_carry,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r48,v48,r40,v40,r56,v56,readLast,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist,htopic]

end Libp2p.FanoutMaintain.ARM64
