import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def readIndexEvents (c : Call)  : List Observation :=
  [(c.base+84,[.read (c.frame+120) 8]),
   (c.base+88,[]),
   (c.base+92,[]),
   (c.base+96,[.read (c.a.state+1352) 8])]

theorem readIndex (e : Boundary c s) (h : At c s t (c.base+84))
    (cur : Context c t)
    (inv16 : t.readVReg64 16 = 0)
    (idx : t.mem.read64 (c.frame+120) = word c.a.index) :
    ∃ u, Segment c.base t (readIndexEvents c) u ∧ At c s u (c.base+100) ∧
      u.mem = t.mem ∧
      Context c u ∧
      u.readVReg64 16 = 0 ∧
      u.readReg64 .x20 = word c.a.index ∧
      u.readReg64 .x21 = word 0 ∧
      u.readReg64 .x22 = word c.a.q.topicCount := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have znow := cur.now
  have zoutput := cur.output
  have grant21 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 120 (by decide) (by decide))))
  have perm24 := h.frame.canRead e (e.geometry.headerRead (k:=1352) (by decide))
  have val24 := h.frame.wordAt e (e.geometry.headerRead (k:=1352) (by decide))
  have data24 := val24.trans e.inputs.topicCount
  have aligned := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  simp [word] at idx
  let path : List (Fin 139) := [21, 22, 23, 24]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 zstate zpeer znow zoutput grant21 perm24 data24 aligned
  have proof : Located c.base t path ∧ trace c.base t path = readIndexEvents c ∧
      u.status = .Running ∧ u.pc = (c.base+100) ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x27 = t.readReg64 .x27 ∧
      u.readReg64 .x19 = t.readReg64 .x19 ∧
      u.readReg64 .x23 = t.readReg64 .x23 ∧
      u.readReg64 .x26 = t.readReg64 .x26 ∧
      u.readVReg64 16 = 0 ∧
      u.readReg64 .x20 = word c.a.index ∧
      u.readReg64 .x21 = word 0 ∧
      u.readReg64 .x22 = word c.a.q.topicCount := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      readIndexEvents,image,h.ipAt,h.stack,h.live,inv16,zstate,zpeer,znow,zoutput,grant21,perm24,data24,aligned,idx,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,samestate,samepeer,samenow,sameoutput,out⟩ := proof
  have atEnd : At c s u (c.base+100) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Context c u := ⟨samestate.trans cur.state,samepeer.trans cur.peer,samenow.trans cur.now,sameoutput.trans cur.output⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
