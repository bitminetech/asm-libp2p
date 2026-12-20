import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def testMeshEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+204,[]),
   (c.base+208,[.read (c.a.cell i+0) 8])]

theorem testMesh (e : Boundary c s) (h : At c s t (c.base+204))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x) :
    ∃ u, Segment c.base t (testMeshEvents c i) u ∧ At c s u (c.base+212) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readReg64 .x9 = (c.a.q.topic i).membership ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = 0 := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have znow := cur.now
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have zparams := cur.params
  have zcell := cur.cell
  have perm52 := h.frame.canRead e (e.geometry.cellRead (k:=0) hi (by decide))
  have val52 := h.frame.wordAt e (e.geometry.cellRead (k:=0) hi (by decide))
  rw [show c.a.cell i + word 0 = c.a.cell i from BitVec.add_zero _] at val52
  have data52 := val52.trans (e.inputs.topic i hi).membership
  let path : List (Fin 139) := [51, 52]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 zstate zpeer znow zoutput zindex ztopic zlimit zparams zcell perm52 data52
  have proof : Located c.base t path ∧ trace c.base t path = testMeshEvents c i ∧
      u.status = .Running ∧ u.pc = c.base+212 ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x9 = (c.a.q.topic i).membership ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = 0 := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      testMeshEvents,image,h.ipAt,h.stack,h.live,inv16,zstate,zpeer,znow,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm52,data52,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,out⟩ := proof
  have atEnd : At c s u (c.base+212) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨cur.state,cur.peer,cur.now,cur.output⟩,cur.index,cur.topic,cur.limit⟩,cur.params,cur.cell⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
