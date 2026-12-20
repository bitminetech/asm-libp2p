import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def excessBranchEvents (c : Call)  : List Observation :=
  [(c.base+448,[.read (c.a.state+1008) 8]),
   (c.base+452,[]),
   (c.base+456,[])]

theorem excessBranch (e : Boundary c s) (h : At c s t (c.base+448))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = x)
    (in0 : t.readReg64 .x0 = count c.a.q) :
    ∃ u, Segment c.base t (excessBranchEvents c) u ∧ At c s u (if c.a.q.ipThreshold < count c.a.q then c.base+460 else c.base+484) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = x ∧
      u.readReg64 .x0 = count c.a.q ∧
      u.readReg64 .x9 = c.a.q.ipThreshold := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have znow := cur.now
  have zoutput := cur.output
  have perm112 := h.frame.canRead e (e.geometry.headerRead (k:=1008) (by decide))
  have val112 := h.frame.wordAt e (e.geometry.headerRead (k:=1008) (by decide))
  have data112 := val112.trans e.inputs.ipThreshold
  have flip : decide (count c.a.q ≤ c.a.q.ipThreshold) =
      !decide (c.a.q.ipThreshold < count c.a.q) := by
    apply Bool.eq_iff_iff.mpr
    simp
  let path : List (Fin 139) := [112, 113, 114]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 in0 zstate zpeer znow zoutput perm112 data112
  have proof : Located c.base t path ∧ trace c.base t path = excessBranchEvents c ∧
      u.status = .Running ∧ u.pc = (if c.a.q.ipThreshold < count c.a.q then c.base+460 else c.base+484) ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x27 = t.readReg64 .x27 ∧
      u.readReg64 .x19 = t.readReg64 .x19 ∧
      u.readReg64 .x23 = t.readReg64 .x23 ∧
      u.readReg64 .x26 = t.readReg64 .x26 ∧
      u.readVReg64 16 = x ∧
      u.readReg64 .x0 = count c.a.q ∧
      u.readReg64 .x9 = c.a.q.ipThreshold := by
    by_cases decision : c.a.q.ipThreshold < count c.a.q <;> simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      excessBranchEvents,image,h.ipAt,h.stack,h.live,inv16,in0,zstate,zpeer,znow,zoutput,perm112,data112,flip,unsignedLE,decision,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,samestate,samepeer,samenow,sameoutput,out⟩ := proof
  have atEnd : At c s u (if c.a.q.ipThreshold < count c.a.q then c.base+460 else c.base+484) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,samenow.trans cur.now,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
