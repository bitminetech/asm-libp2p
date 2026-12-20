import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def applyCapEvents (c : Call)  : List Observation :=
  [(c.base+400,[])]

theorem applyCap (e : Boundary c s) (h : At c s t (c.base+400))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = x)
    (inv1 : t.readVReg64 1 = c.a.q.cap) :
    ∃ u, Segment c.base t (applyCapEvents c) u ∧ At c s u (c.base+404) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = Binary64.minimum .arm64 x c.a.q.cap := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have znow := cur.now
  have zoutput := cur.output
  let path : List (Fin 139) := [100]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 inv1 zstate zpeer znow zoutput
  have proof : Located c.base t path ∧ trace c.base t path = applyCapEvents c ∧
      u.status = .Running ∧ u.pc = c.base+404 ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readVReg64 16 = Binary64.minimum .arm64 x c.a.q.cap := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      applyCapEvents,image,h.ipAt,h.stack,h.live,inv16,inv1,zstate,zpeer,znow,zoutput,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,ScoreDelivery.ARM64.capEq,Binary64.minimum,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,out⟩ := proof
  have atEnd : At c s u (c.base+404) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Context c u := ⟨cur.state,cur.peer,cur.now,cur.output⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
