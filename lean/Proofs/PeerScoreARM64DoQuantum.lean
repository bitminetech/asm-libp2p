import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def doQuantumEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+220,[.read (c.a.cell i+8) 8]),
   (c.base+224,[]),
   (c.base+228,[.read (c.a.params i+16) 8]),
   (c.base+232,[]),
   (c.base+236,[]),
   (c.base+240,[])]

theorem doQuantum (e : Boundary c s) (h : At c s t (c.base+220))
    {i : Nat} (hi : i < c.a.q.topicCount)
    (cur : Active c t i)
    (inv16 : t.readVReg64 16 = x)
    (inv17 : t.readVReg64 17 = y) :
    ∃ u, Segment c.base t (doQuantumEvents c i) u ∧ At c s u (c.base+244) ∧
      u.mem = t.mem ∧
      Active c u i ∧
      u.readVReg64 16 = x ∧
      u.readVReg64 17 = y ∧
      u.readReg64 .x10 = age c.a.q (c.a.q.topic i) ∧
      u.readReg64 .x12 = quanta c.a.q (c.a.q.topic i) := by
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
  have perm55 := h.frame.canRead e (e.geometry.cellRead (k:=8) hi (by decide))
  have val55 := h.frame.wordAt e (e.geometry.cellRead (k:=8) hi (by decide))
  have data55 := val55.trans (e.inputs.topic i hi).graft
  have perm57 := h.frame.canRead e (e.geometry.paramsRead (k:=16) hi (by decide))
  have val57 := h.frame.wordAt e (e.geometry.paramsRead (k:=16) hi (by decide))
  have data57 := val57.trans (e.inputs.topic i hi).quantum
  have nz : (if (c.a.q.topic i).quantum = 0 then (1 : Word) else (c.a.q.topic i).quantum) ≠ 0 := by
    split
    · decide
    · assumption
  simp at nz
  let path : List (Fin 139) := [55, 56, 57, 58, 59, 60]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 inv17 zstate zpeer znow zoutput zindex ztopic zlimit zparams zcell perm55 data55 perm57 data57
  have proof : Located c.base t path ∧ trace c.base t path = doQuantumEvents c i ∧
      u.status = .Running ∧ u.pc = (c.base+244) ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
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
      u.readReg64 .x10 = age c.a.q (c.a.q.topic i) ∧
      u.readReg64 .x12 = quanta c.a.q (c.a.q.topic i) := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      doQuantumEvents,image,h.ipAt,h.stack,h.live,inv16,inv17,zstate,zpeer,znow,zoutput,zindex,ztopic,zlimit,zparams,zcell,perm55,data55,perm57,data57,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,age,quanta,nz,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,samestate,samepeer,samenow,sameoutput,sameindex,sametopic,samelimit,sameparams,samecell,out⟩ := proof
  have atEnd : At c s u (c.base+244) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Active c u i := ⟨⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,samenow.trans cur.now,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩,sameparams.trans cur.params,samecell.trans cur.cell⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
