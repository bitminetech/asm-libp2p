import Proofs.PeerScoreARM64Saving
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def save0Events (c : Call)  : List Observation :=
  [(c.base,[.write (c.frame+0) 8,.write (c.frame+8) 8]),
   (c.base+4,[])]


theorem push0 (e : Boundary c s) :
    ∃ u, Segment c.base s (save0Events c) u ∧ Saving c s u 2 2 := by
  have saved : Saved c s s.mem 0 := by intro j hj;omega
  have frame := Same.refl c s
  have image := e.code
  have pc := e.start
  have sp := e.sp
  have live := e.live
  have a := e.link
  have b : s.readReg64 .x29 = s.readReg64 .x29 := rfl
  have align := PeerEvict.ARM64.spAlignedOf ({s with sp := c.stack} : State) e.alignment
  have after := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have wr1 := frame.write _ _ (e.writes _ (.inl (c.localAt 0 (by decide) (by decide))))
  have wr2 := frame.write _ _ (e.writes _ (.inl (c.localAt 8 (by decide) (by decide))))
  have pair := savePair e saved frame (by decide)
  let path : List (Fin 139) := [0,1]
  let u := roll c.base s path
  have mid := loaded e pair.2
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,Call.frame,BitVec.sub_eq_add_neg,savedValue] at wr1 wr2 pc sp image a align after mid
  have ready : Located c.base s path ∧ trace c.base s path = save0Events c ∧
      u.pc = c.base + word (4*2) ∧ u.sp = c.frame ∧ u.status = .Running ∧
      u.mem = (s.mem.write64 (c.frame+0) (savedValue c s 0)).write64
        (c.frame+8) (savedValue c s 1) ∧ kept s u := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,Call.frame,BitVec.sub_eq_add_neg,save0Events,savedValue,live,wr1,wr2,pc,sp,image,a,align,after,mid]
  obtain ⟨loc,tr,p1,p2,p3,mem,p4⟩ := ready
  refine ⟨u,tr ▸ loc.run,⟨p1,p2,p3,?_,?_,p4,?_⟩⟩
  · rw [mem];exact pair.2
  · rw [mem];exact pair.1
  · intro j ne
    change j ≠ 29#5 at ne
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,ne]

end Libp2p.PeerScore.ARM64
