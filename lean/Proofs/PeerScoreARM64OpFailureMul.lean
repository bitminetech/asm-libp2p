import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {a b : Word} {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def opFailureMulEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+332,[.read (c.a.cell i+40) 8]),
   (c.base+336,[.read (c.a.params i+104) 8]),
   (c.base+340,[])]

theorem opFailureMul (e : Boundary c s) (h : At c s t (c.base+332))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y) :
    ∃ u, Segment c.base t (opFailureMulEvents c i) u ∧ At c s u (c.base+344) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = y ∧
      u.readVReg64 7 = Binary64.mul .arm64 (c.a.q.topic i).failure (c.a.q.topic i).failureWeight := by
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
  have perm83 := h.frame.canRead e (e.geometry.cellRead (k:=40) hi (by decide))
  have val83 := h.frame.wordAt e (e.geometry.cellRead (k:=40) hi (by decide))
  have data83 := val83.trans (e.inputs.topic i hi).failure
  have perm84 := h.frame.canRead e (e.geometry.paramsRead (k:=104) hi (by decide))
  have val84 := h.frame.wordAt e (e.geometry.paramsRead (k:=104) hi (by decide))
  have data84 := val84.trans (e.inputs.topic i hi).failureWeight
  let path : List (Fin 139) := [83, 84, 85]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 inv17 zstate zpeer znow zoutput zindex ztopic zlimit zparams zcell perm83 data83 perm84 data84
  have proof : Located c.base t path ∧ trace c.base t path = opFailureMulEvents c i ∧
      u.status = .Running ∧ u.pc = (c.base+344) ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x27 = t.readReg64 .x27 ∧
      u.readReg64 .x19 = t.readReg64 .x19 ∧
      u.readReg64 .x23 = t.readReg64 .x23 ∧
      u.readReg64 .x26 = t.readReg64 .x26 ∧
      u.readReg64 .x20 = t.readReg64 .x20 ∧
      u.readReg64 .x21 = t.readReg64 .x21 ∧
      u.readReg64 .x22 = t.readReg64 .x22 ∧
      u.readReg64 .x24 = t.readReg64 .x24 ∧
      u.readReg64 .x25 = t.readReg64 .x25 ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = y ∧
      u.readVReg64 7 = Binary64.mul .arm64 (c.a.q.topic i).failure (c.a.q.topic i).failureWeight := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      opFailureMulEvents,image,h.ipAt,h.stack,h.live,inv16,inv17,zstate,zpeer,znow,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm83,data83,perm84,data84,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,Binary64.mul,Binary64.add,Binary64.sub,Binary64.square,fpAdd64,fpMul64,fpSub64,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,samestate,samepeer,samenow,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (c.base+344) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,samenow.trans cur.now,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
