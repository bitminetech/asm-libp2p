import Models.CtlPruneARM64Parse
import Proofs.CtlPruneARM64Begin

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

structure Cursor (c : Call) (s t : State) (pos : Nat) (f : Fields) : Prop extends
    At c s t (c.base+60) pos f where
  fresh : Inputs c.a t.mem.read64 t.mem.read8

theorem initialData (e : Boundary c s) : Inputs c.a s.mem.read64 s.mem.read8 := by
  exact e.inputs

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ Cursor c s t 0 (initial c.a.q) := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hrequest := e.request
  have htopics := e.topics
  have hcells := e.cells
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have wr0 := (e.writes (c.frame) (.inl (.inl rfl)))
  have wr1 := (e.writes (c.frame+8) (.inl (.inr (.inl rfl))))
  have im1 := loaded e (safe1 e)
  have wr2 := (safe1 e).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl (.inr (.inr (.inl rfl)))))
  have im2 := loaded e (safe2 e)
  have wr3 := (safe2 e).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))))
  have im3 := loaded e (safe3 e)
  have wr4 := (safe3 e).write (c.frame+32) 8 (e.writes (c.frame+32) (.inl (.inr (.inr (.inr (.inr (.inl rfl)))))))
  have im4 := loaded e (safe4 e)
  have read5 := (safe4 e).read (c.a.request) 8 (e.reads (c.a.request) (.inr (.inl rfl)))
  have val5 := ((intact4 e).header (initialData e).header).1
  have wr5 := (safe4 e).write (c.frame+40) 8 (e.writes (c.frame+40) (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  have im5 := loaded e (safe5 e)
  have read8 := (safe5 e).read (c.a.request+8) 8 (e.reads (c.a.request+8) (.inr (.inr (.inl rfl))))
  have val8 := ((intact5 e).header (initialData e).header).2.1
  have wr6 := (safe5 e).write (c.frame+48) 8 (e.writes (c.frame+48) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
  have im6 := loaded e (safe6 e)
  have wr7 := (safe6 e).write (c.frame+56) 8 (e.writes (c.frame+56) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))
  have im7 := loaded e (safe7 e)
  have wr8 := (safe7 e).write (c.frame+64) 8 (e.writes (c.frame+64) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))
  have im8 := loaded e (safe8 e)
  have read13 := (safe8 e).read (c.a.request+24) 8 (e.reads (c.a.request+24) (.inr (.inr (.inr (.inr (.inl rfl))))))
  have val13 := ((intact8 e).header (initialData e).header).2.2.2.1
  have wr9 := (safe8 e).write (c.frame+72) 8 (e.writes (c.frame+72) (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))
  simp [word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9] at hstart hlive hinput hrequest htopics hcells hsp hlink hcode alignstack alignframe wr0 wr1 im1 wr2 im2 wr3 im3 wr4 im4 read5 val5 wr5 im5 read8 val8 wr6 im6 wr7 im7 wr8 im8 read13 val13 wr9
  let path : List (Fin 105) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  have run : Located c.base s path ∧ trace c.base s path = leadEvents c := by
    simp [path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9]
  let t := roll c.base s path
  have mem : t.mem = spill9 c s := by simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9]
  have slots : Slots c s (view (spill9 c s)) 0 (initial c.a.q) := by
    simp only [view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,writeView]
    exact savedWords e _
  refine ⟨t,run.2 ▸ run.1.run,⟨⟨⟨?_,by rw [mem]; exact safe9 e,?_,by rw [mem]; exact slots⟩,?_,?_⟩,
    by rw [mem]; exact (intact9 e).inputs e.geometry (initialData e)⟩⟩
  · simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9]
  · refine ⟨by simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9],?_,by intros; rfl⟩
    intro j lo hi
    have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
    obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
    simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9]
  all_goals simp [t,path,trace,Located,roll,
      scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,Call.io,Call.decoder,Call.remove,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      view,leadEvents,Args.source,spill0,spill1,spill2,spill3,spill4,spill5,spill6,spill7,spill8,spill9,
      hstart,hlive,hinput,hrequest,htopics,hcells,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,im1,wr2,im2,wr3,im3,wr4,im4,read5,val5,wr5,im5,read8,val8,wr6,im6,wr7,im7,wr8,im8,read13,val13,wr9]

end Libp2p.CtlPrune.ARM64
