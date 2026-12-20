import Proofs.PeerScoreARM64Compute
import Models.PeerScoreARM64ABI
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def publishEvents (c : Call)  : List Observation :=
  [(c.base+520,[.write (c.a.output+0) 8]),
   (c.base+524,[])]


theorem slotsOutput (e : Boundary c s) (h : Slots c s m) :
    Slots c s (m.write64 c.a.output x) := by
  intro j hj
  have cell := (PeerEvict.ARM64.Stable.refl (covers c.a.output 8) m).word (p:=c.a.output) (v:=x)
    (fun b hb => ⟨hb.choose.val,hb.choose.isLt,hb.choose_spec⟩)
  refine Eq.trans (RandomBlock.cell64 ?_) (h j hj)
  intro k
  apply cell.2.2.2
  intro bad
  exact e.stackApart _ (e.slot _ (c.localAt (8*j) (by omega) (by omega)) _
    ⟨k.val,k.isLt,rfl⟩) (.inr (.inr bad))

theorem publish (e : Boundary c s) (h : At c s t (c.base+520)) (cur : Context c t)
    (ans : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (publishEvents c) u ∧ At c s u (c.base+528) ∧
      u.readReg64 .x0 = 0 ∧ u.mem.read64 c.a.output = x := by
  have image := loaded e h.frame
  have wr := h.frame.write _ _ (e.writes _ (.inr rfl))
  have fr := Same.writeAt e h.frame (.inr (show c.a.output = c.a.output from rfl)) x
  have next := loaded e fr
  have out := cur.output
  let path : List (Fin 139) := [130,131]
  let u := roll c.base t path
  simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,BitVec.truncate] at out ans next
  have result : Located c.base t path ∧ trace c.base t path = publishEvents c ∧
      u.status = .Running ∧ u.pc = c.base+528 ∧ u.sp = c.frame ∧
      u.mem = t.mem.write64 c.a.output x ∧ kept t u ∧ u.readReg64 .x0 = 0 := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,h.ipAt,h.stack,h.live,ans,out,wr,image,next,publishEvents,BitVec.truncate]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,status⟩ := result
  refine ⟨u,tr ▸ loc.run,⟨⟨live,by rw [mem];exact fr,h.keep.trans keep,?_⟩,pc,sp⟩,status,?_⟩
  · rw [mem];exact slotsOutput e h.saved
  · rw [mem];exact RandomBlock.store_load _ _ _

end Libp2p.PeerScore.ARM64
