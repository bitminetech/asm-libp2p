import Proofs.FanoutListARM64Begin

namespace Libp2p.FanoutList.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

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
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 48) (by simp [Args.buffers])
    exact (Unchanged.whole (fun _ y => keep _ (y.within (by decide)))).trans e.inputs.header.1
  have r16 := (safe7 e).read (c.a.transfer+16) 8 (e.reads (c.a.transfer+16) (.inr (.inl (.inr (.inr (.inl rfl))))))
  have v16 : peek (spill7 c s) (c.a.transfer+16) = word c.a.q.degree := by
    rw [readView]
    have keep := (intact7 e).buffer (p := c.a.transfer) (n := 48) (by simp [Args.buffers])
    exact (keep.part (i := 16) (by decide)).whole.trans e.inputs.header.2.2.1
  have r40 := (safe9 e).read (c.a.transfer+40) 8 (e.reads (c.a.transfer+40) (.inr (.inl (.inr (.inr (.inr (.inr (.inr rfl))))))))
  have v40 : peek (spill9 c s) (c.a.transfer+40) = c.a.q.now := by
    rw [readView]
    have keep := (intact9 e).buffer (p := c.a.transfer) (n := 48) (by simp [Args.buffers])
    exact (keep.part (i := 40) (by decide)).whole.trans e.inputs.header.2.2.2.2.2
  have stamp := (safe9 e).write (c.a.topic+304) 8 (e.writes (c.a.topic+304) (.inr (.inl rfl)))
  have iprev := loaded e (stampedSafe e)
  have readPrev := (stampedSafe e).read (c.a.topic+296) 8 (e.reads (c.a.topic+296) (.inr (.inr (.inl rfl))))
  have prev : peek (stamped c s) (c.a.topic+296) = c.a.q.previous := by
    rw [readView]
    exact (stampedInput e).previous
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9] at hstart hlive hpeers hcolumn htransfer hlist htopic hdrbg hsp hlink hcode halignment haligned align aligned w0 w1 i1 w2 w3 i3 w4 w5 i5 w6 w7 i7 w8 w9 i9 r0 v0 r16 v16 r40 v40 stamp iprev readPrev prev
  let path : List (Fin 49) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  have run : Located c.base s path ∧ trace c.base s path = leadEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev]
  let t := roll c.base s path
  have mem : t.mem = stamped c s := by
    simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
  refine ⟨t,run.2 ▸ run.1.run,⟨⟨⟨?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
  · rw [mem]
    exact stampedSafe e
  · constructor
    · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
    · intro j hj up
      have exclude : ∀ k : BitVec 5, 18 ≤ k.toNat → k.toNat < 29 →
          k ≠ 6#5 ∧ k ≠ 7#5 ∧ k ≠ 29#5 := by decide
      obtain ⟨a,b,d⟩ := exclude j hj up
      by_cases zero : c.a.q.previous = 0#64 <;> simp [t,a,b,d,zero,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
  · rw [mem]
    exact stampedSlots e
  · by_cases prevZero : c.a.q.previous = 0#64 <;>
      simp [t,prevZero,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
  · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]
  · rw [mem]
    exact stampedInput e
  all_goals simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,Crypto.ARM64.Imported.returnStable,Crypto.ARM64.Imported.nonMemory,Crypto.ARM64.Imported.controlStable,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,stamped,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hpeers,hcolumn,htransfer,hlist,htopic,hdrbg,hsp,hlink,hcode,halignment,haligned,align,aligned,w0,w1,i1,w2,w3,i3,w4,w5,i5,w6,w7,i7,w8,w9,i9,r0,v0,r16,v16,r40,v40,stamp,iprev,readPrev,prev] <;> split <;> simp [hpeers,hcolumn,htransfer,hlist]

end Libp2p.FanoutList.ARM64
