import Models.MuxErrorARM64Events
import Proofs.MuxErrorARM64Facts

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem savedWord (e : Boundary c s) (m : Arm64.Memory) (x y v : Word)
    (w : c.localWord x) (k : c.localWord y) (ne : x ≠ y) : (m.write64 x v).read64 y = m.read64 y :=
  (keepStore _ _ (e.isolated _ w _ k ne).flip).whole

theorem savedHere (m : Arm64.Memory) (x v : Word) : (m.write64 x v).read64 x = v :=
  RandomBlock.store_load _ _ _

theorem initialData (e : Boundary c s) : Inputs c.a s.mem.read64 := by
  exact e.inputs


private theorem first (e : Boundary c s) :
    ∃ t, Segment c.base s [(c.base,[.write c.frame 8,.write (c.frame+8) 8]),
      (c.base+4,[]),(c.base+8,[.read c.a.input 8]),(c.base+12,[])] t ∧
      t.pc = c.base+16 ∧ t.sp = c.frame ∧ t.status = .Running ∧
      Same c s t.mem ∧ kept s t ∧ Untouched c.a s.mem t.mem ∧
      t.mem.read64 c.frame = s.readReg64 .x29 ∧ t.mem.read64 (c.frame+8) = c.caller ∧
      t.readReg64 .x0 = c.a.state ∧ t.readReg64 .x1 = c.a.input ∧
      t.readReg64 .x2 = c.a.actions ∧ t.readReg64 .x3 = c.a.now ∧
      t.readReg64 .x4 = word (offset c.a.q) ∧ t.readReg64 .x5 = 7#64 := by
  have hstart := e.start
  have hlive := e.live
  have hinput := e.input
  have hstate := e.state
  have hactions := e.actions
  have hnow := e.now
  have hsp := e.sp
  have hlink := e.link
  have hcode := e.code
  have alignstack := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have alignframe := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  let m0 := poke s.mem (c.frame) (s.readReg64 .x29)
  have f0 : Same c s m0 := Same.writeAt e (Same.refl c s) (.inl ⟨0,by decide,by decide,by decide,by simp [word]⟩) _
  have u0 : Untouched c.a s.mem (view m0) :=
    (localUntouched e s.mem ⟨0,by decide,by decide,by decide,by simp [word]⟩ _)
  have wr0 := (e.writes (c.frame) (.inl ⟨0,by decide,by decide,by decide,by simp [word]⟩))
  let m1 := poke m0 (c.frame+8) (c.caller)
  have f1 : Same c s m1 := Same.writeAt e f0 (.inl ⟨8,by decide,by decide,by decide,rfl⟩) _
  have u1 : Untouched c.a s.mem (view m1) :=
    u0.trans (localUntouched e m0 ⟨8,by decide,by decide,by decide,rfl⟩ _)
  have wr1 := (f0).write (c.frame+8) 8 (e.writes (c.frame+8) (.inl ⟨8,by decide,by decide,by decide,rfl⟩))
  have image1 := loaded e f1
  have rd24 := (f1).read (c.a.input) 8 (e.reads (c.a.input) (.inr (.selected)))
  have val24 : peek m1 (c.a.input) = word (offset c.a.q) := by
    rw [readView]
    exact (Unchanged.whole (p:=c.a.input) (m:=s.mem) (t:=m1)
      (fun x hx => u1 x (Args.readable e.geometry .selected hx))).trans (initialData e).selected
  simp [Call.frame,BitVec.sub_eq_add_neg,word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m0,m1] at hstart hlive hinput hstate hactions hnow hsp hlink hcode alignstack alignframe wr0 wr1 image1 rd24 val24
  let path : List (Fin 11) := [0,1,2,3]
  have run : Located c.base s path ∧ trace c.base s path = [(c.base,[.write c.frame 8,.write (c.frame+8) 8]),
      (c.base+4,[]),(c.base+8,[.read c.a.input 8]),(c.base+12,[])] := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  let t := roll c.base s path
  have mem : t.mem = m1 := by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  have fp : t.mem.read64 c.frame = s.readReg64 .x29 := by
    rw [mem]
    change ((s.mem.write64 c.frame _).write64 (c.frame+8) c.caller).read64 _ = _
    rw [savedWord e _ (c.frame+8) c.frame _ ⟨8,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp),savedHere]
  have link : t.mem.read64 (c.frame+8) = c.caller := by rw [mem];exact savedHere _ _ _
  refine ⟨t,run.2 ▸ run.1.run,?_,?_,?_,by rw [mem];exact f1,?_,by rw [mem];exact u1,fp,link,?_,?_,?_,?_,?_,?_⟩
  · simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  · simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  · simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  · refine ⟨by simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24],?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simp [t,a,b,d,f,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
    · intro j _ _
      simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]
  all_goals simp [t,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,Call.frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,Reg.lr,Reg.x29,
      leadEvents,m0,m1,hstart,hlive,hinput,hstate,hactions,hnow,hsp,hlink,hcode,alignstack,alignframe,wr0,wr1,image1,rd24,val24]


theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ At c s t (c.base+24) ∧
      Untouched c.a s.mem t.mem ∧
      t.readReg64 .x0 = c.a.state ∧ t.readReg64 .x1 = c.a.input ∧
      t.readReg64 .x2 = c.a.actions ∧ t.readReg64 .x3 = c.a.now := by
  obtain ⟨t,run1,ip,sp,live,f1,k1,u1,fp,link,r0,r1,r2,r3,r4,r5⟩ := first e
  have align := PeerEvict.ARM64.spAlignedOf ({t with sp := c.frame} : State) e.aligned
  have image1 := loaded e f1
  let m2 := poke t.mem (c.frame+16) (7#64)
  have f2 : Same c s m2 := Same.writeAt e f1 (.inl ⟨16,by decide,by decide,by decide,rfl⟩) _
  have u2 : Untouched c.a s.mem (view m2) :=
    u1.trans (localUntouched e t.mem ⟨16,by decide,by decide,by decide,rfl⟩ _)
  have wr2 := (f1).write (c.frame+16) 8 (e.writes (c.frame+16) (.inl ⟨16,by decide,by decide,by decide,rfl⟩))
  have image2 := loaded e f2
  let m3 := poke m2 (c.frame+24) (word (offset c.a.q))
  have f3 : Same c s m3 := Same.writeAt e f2 (.inl ⟨24,by decide,by decide,by decide,rfl⟩) _
  have u3 : Untouched c.a s.mem (view m3) :=
    u2.trans (localUntouched e m2 ⟨24,by decide,by decide,by decide,rfl⟩ _)
  have wr3 := (f2).write (c.frame+24) 8 (e.writes (c.frame+24) (.inl ⟨24,by decide,by decide,by decide,rfl⟩))
  have image3 := loaded e f3
  have hs : Slots c s (view m3) := by
    simp only [m3,m2,poke,view]
    refine ⟨?_,?_,?_,?_⟩
    · rw [savedWord e _ (c.frame+24) (c.frame) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+16) (c.frame) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨0,by decide,by decide,by decide,by simp [word]⟩ (by simp [BitVec.add_assoc]), fp]
    · rw [savedWord e _ (c.frame+24) (c.frame+8) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedWord e _ (c.frame+16) (c.frame+8) _ ⟨16,by decide,by decide,by decide,rfl⟩ ⟨8,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), link]
    · rw [savedWord e _ (c.frame+24) (c.frame+16) _ ⟨24,by decide,by decide,by decide,rfl⟩ ⟨16,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc]), savedHere]
    · rw [savedHere]
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,m2,m3] at ip sp live image1 align r0 r1 r2 r3 r4 r5 wr2 wr3 image2
  let path : List (Fin 11) := [4, 5]
  have run : Located c.base t path ∧ trace c.base t path = [(c.base+16,[.write (c.frame+16) 8]),(c.base+20,[.write (c.frame+24) 8])] := by
    simp [path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2]
  let u := roll c.base t path
  have mem : u.mem = m3 := by simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2]
  have run2 : Segment c.base t [(c.base+16,[.write (c.frame+16) 8]),(c.base+20,[.write (c.frame+24) 8])] u := run.2 ▸ run.1.run
  refine ⟨u,run1.append run2,⟨⟨?_,by rw [mem];exact f3,?_,by rw [mem];exact hs⟩,?_,?_⟩,
    by rw [mem];exact u3,?_,?_,?_,?_⟩
  · simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2]
  · refine ⟨by simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2] using k1.1,?_,?_⟩
    · intro j lo hi
      have exclude : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 →
      j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 2#5 ∧ j ≠ 3#5 ∧ j ≠ 4#5 ∧ j ≠ 5#5 ∧ j ≠ 6#5 ∧ j ≠ 7#5 ∧
      j ≠ 8#5 ∧ j ≠ 9#5 ∧ j ≠ 29#5 ∧ j ≠ 30#5 := by decide
      obtain ⟨a,b,d,f0,g,k,l,m,n,o,q,r⟩ := exclude j lo hi
      simpa [u,a,b,d,f0,g,k,l,m,n,o,q,r,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2] using k1.2.1 j lo hi
    · intro j h0 h1
      simpa [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2] using k1.2.2 j h0 h1
  all_goals simp [u,path,trace,Located,roll,
      r64,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,
      evalAddrMode,MemWidth.bytes,address,logic,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.xzr,
      kept,retained,ScoreMeshLeave.ARM64.retained,Reg.x8,Reg.x9,ambient,State.readVReg128,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      m2,m3,
      ip,sp,live,image1,align,r0,r1,r2,r3,r4,r5,wr2,wr3,image2]

end Libp2p.MuxError.ARM64
