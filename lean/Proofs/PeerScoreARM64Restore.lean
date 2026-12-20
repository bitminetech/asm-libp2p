import Proofs.PeerScoreARM64Publish
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def restoreEvents (c : Call)  : List Observation :=
  [(c.base+528,[.read (c.frame+80) 8,.read (c.frame+88) 8]),
   (c.base+532,[.read (c.frame+64) 8,.read (c.frame+72) 8]),
   (c.base+536,[.read (c.frame+48) 8,.read (c.frame+56) 8]),
   (c.base+540,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+544,[.read (c.frame+16) 8,.read (c.frame+24) 8]),
   (c.base+548,[.read (c.frame+0) 8,.read (c.frame+8) 8]),
   (c.base+552,[])]


theorem restore (e : Boundary c s) (h : At c s t (c.base+528)) (status : t.readReg64 .x0 = 0) :
    ∃ u, Segment c.base t (restoreEvents c) u ∧ u.mem = t.mem ∧ Restored c s u := by
  have image := loaded e h.frame
  have aligned := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have pop : c.frame + 160#64 = c.stack := BitVec.sub_add_cancel _ _
  have w0 := h.saved 0 (by decide)
  have p0 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 0 (by decide) (by decide))))
  have w1 := h.saved 1 (by decide)
  have p1 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 8 (by decide) (by decide))))
  have w2 := h.saved 2 (by decide)
  have p2 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 16 (by decide) (by decide))))
  have w3 := h.saved 3 (by decide)
  have p3 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 24 (by decide) (by decide))))
  have w4 := h.saved 4 (by decide)
  have p4 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 32 (by decide) (by decide))))
  have w5 := h.saved 5 (by decide)
  have p5 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 40 (by decide) (by decide))))
  have w6 := h.saved 6 (by decide)
  have p6 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 48 (by decide) (by decide))))
  have w7 := h.saved 7 (by decide)
  have p7 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 56 (by decide) (by decide))))
  have w8 := h.saved 8 (by decide)
  have p8 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 64 (by decide) (by decide))))
  have w9 := h.saved 9 (by decide)
  have p9 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 72 (by decide) (by decide))))
  have w10 := h.saved 10 (by decide)
  have p10 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 80 (by decide) (by decide))))
  have w11 := h.saved 11 (by decide)
  have p11 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 88 (by decide) (by decide))))
  let path : List (Fin 139) := [132,133,134,135,136,137,138]
  let u := roll c.base t path
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,savedValue] at aligned status w0 p0 w1 p1 w2 p2 w3 p3 w4 p4 w5 p5 w6 p6 w7 p7 w8 p8 w9 p9 w10 p10 w11 p11
  have ok : Located c.base t path ∧ trace c.base t path = restoreEvents c ∧
      u.mem = t.mem ∧ u.readReg64 .x0 = 0 ∧ u.status = .Running ∧
      u.pc = c.caller ∧ u.sp = c.stack ∧ u.readReg64 .lr = c.caller ∧ kept t u ∧
      u.readReg64 .x19 = s.readReg64 .x19 ∧
      u.readReg64 .x20 = s.readReg64 .x20 ∧
      u.readReg64 .x21 = s.readReg64 .x21 ∧
      u.readReg64 .x22 = s.readReg64 .x22 ∧
      u.readReg64 .x23 = s.readReg64 .x23 ∧
      u.readReg64 .x24 = s.readReg64 .x24 ∧
      u.readReg64 .x25 = s.readReg64 .x25 ∧
      u.readReg64 .x26 = s.readReg64 .x26 ∧
      u.readReg64 .x27 = s.readReg64 .x27 ∧
      u.readReg64 .x28 = s.readReg64 .x28 ∧
      u.readReg64 .x29 = s.readReg64 .x29 := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,restoreEvents,h.ipAt,h.live,h.stack,image,pop,
      aligned,status,w0,p0,w1,p1,w2,p2,w3,p3,w4,p4,w5,p5,w6,p6,w7,p7,w8,p8,w9,p9,w10,p10,w11,p11]
  obtain ⟨loc,tr,mem,zero,live,pc,sp,lr,keep,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29⟩ := ok
  exact ⟨u,tr ▸ loc.run,mem,⟨zero,live,pc,sp,lr,h.keep.trans keep,
    x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29⟩⟩

def events (c : Call) := computeEvents c ++ (publishEvents c ++ restoreEvents c).map Event.localStep

theorem complete (e : Boundary c s) (lib : Linked c s) :
    ∃ u, Path c s (events c) u ∧ Restored c s u ∧ Same c s u.mem ∧
      u.mem.read64 c.a.output = (reference .arm64 c.a.q).2 := by
  obtain ⟨_,r1,h1,c1,total⟩ := compute e lib
  obtain ⟨_,r2,h2,status,value⟩ := publish e h1 c1 total
  obtain ⟨u,r3,mem,post⟩ := restore e h2 status
  exact ⟨u,r1.append (.localSteps (r2.append r3)),post,by rw [mem];exact h2.frame,by rw [mem];exact value⟩

end Libp2p.PeerScore.ARM64
