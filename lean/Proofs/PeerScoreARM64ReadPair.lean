import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def readPairEvents (c : Call) (_i : Nat) : List Observation :=
  [(c.base+184,[.read (c.frame+144) 8]),
   (c.base+188,[.read (c.frame+136) 8]),
   (c.base+192,[.read (c.frame+152) 8]),
   (c.base+196,[]),
   (c.base+200,[])]

theorem readPair (e : Boundary c s) (h : At c s t (c.base+184))
    {i : Nat} (_hi : i < c.a.q.topicCount)
    (cur : Cursor c t i)
    (inv16 : t.readVReg64 16 = x)
    (in24 : t.readReg64 .x24 = c.a.params i)
    (res : t.mem.read64 (c.frame+144) = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i)) :
    ∃ u, Segment c.base t (readPairEvents c i) u ∧ At c s u (c.base+204) ∧
      u.mem = t.mem ∧
      Cursor c u i ∧
      u.readVReg64 16 = x ∧
      u.readReg64 .x24 = c.a.params i ∧
      u.readReg64 .x25 = c.a.cell i := by
  have image := loaded e h.frame
  have zstate := cur.state
  have zpeer := cur.peer
  have znow := cur.now
  have zoutput := cur.output
  have zindex := cur.index
  have ztopic := cur.topic
  have zlimit := cur.limit
  have grant46 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 144 (by decide) (by decide))))
  have grant47 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 136 (by decide) (by decide))))
  have grant48 := h.frame.read _ _ (e.reads _ (.inl (c.localAt 152 (by decide) (by decide))))
  have aligned := PeerEvict.ARM64.spAlignedOf ({s with sp := c.frame} : State) e.aligned
  simp [word] at res
  let path : List (Fin 139) := [46, 47, 48, 49, 50]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at inv16 in24 zstate zpeer znow zoutput zindex ztopic zlimit grant46 grant47 grant48 aligned
  have proof : Located c.base t path ∧ trace c.base t path = readPairEvents c i ∧
      u.status = .Running ∧ u.pc = (c.base+204) ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x27 = t.readReg64 .x27 ∧
      u.readReg64 .x19 = t.readReg64 .x19 ∧
      u.readReg64 .x23 = t.readReg64 .x23 ∧
      u.readReg64 .x26 = t.readReg64 .x26 ∧
      u.readReg64 .x20 = t.readReg64 .x20 ∧
      u.readReg64 .x21 = t.readReg64 .x21 ∧
      u.readReg64 .x22 = t.readReg64 .x22 ∧
      u.readVReg64 16 = x ∧
      u.readReg64 .x24 = c.a.params i ∧
      u.readReg64 .x25 = c.a.cell i := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      readPairEvents,image,h.ipAt,h.stack,h.live,inv16,in24,zstate,zpeer,znow,zoutput,zindex,ztopic,zlimit,grant46,grant47,grant48,aligned,res,Args.cell,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,samestate,samepeer,samenow,sameoutput,sameindex,sametopic,samelimit,out⟩ := proof
  have atEnd : At c s u (c.base+204) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  have post : Cursor c u i := ⟨⟨samestate.trans cur.state,samepeer.trans cur.peer,samenow.trans cur.now,sameoutput.trans cur.output⟩,sameindex.trans cur.index,sametopic.trans cur.topic,samelimit.trans cur.limit⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,post,out⟩

end Libp2p.PeerScore.ARM64
