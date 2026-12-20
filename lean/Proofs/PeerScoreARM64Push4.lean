import Proofs.PeerScoreARM64Saving
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def save4Events (c : Call)  : List Observation :=
  [(c.base+16,[.write (c.frame+48) 8,.write (c.frame+56) 8])]


theorem push4 (e : Boundary c s) (h : Saving c s t 4 6) :
    ∃ u, Segment c.base t (save4Events c) u ∧ Saving c s u 5 8 := by
  have saved := h.saved
  have frame := h.frame
  have image := loaded e h.frame
  have pc := h.pc
  have sp := h.sp
  have live := h.live
  have a := h.old 23 (by decide)
  have b := h.old 24 (by decide)
  have align := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  have wr1 := frame.write _ _ (e.writes _ (.inl (c.localAt 48 (by decide) (by decide))))
  have wr2 := frame.write _ _ (e.writes _ (.inl (c.localAt 56 (by decide) (by decide))))
  have pair := savePair e saved frame (by decide)
  let path : List (Fin 139) := [4]
  let u := roll c.base t path
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,savedValue] at wr1 wr2 pc sp image a align b
  have ready : Located c.base t path ∧ trace c.base t path = save4Events c ∧
      u.pc = c.base + word (4*5) ∧ u.sp = c.frame ∧ u.status = .Running ∧
      u.mem = (t.mem.write64 (c.frame+48) (savedValue c s 6)).write64
        (c.frame+56) (savedValue c s 7) ∧ kept t u := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,save4Events,savedValue,live,wr1,wr2,pc,sp,image,a,align,b]
  obtain ⟨loc,tr,p1,p2,p3,mem,p4⟩ := ready
  refine ⟨u,tr ▸ loc.run,⟨p1,p2,p3,?_,?_,h.keep.trans p4,?_⟩⟩
  · rw [mem];exact pair.2
  · rw [mem];exact pair.1
  · exact h.old

end Libp2p.PeerScore.ARM64
