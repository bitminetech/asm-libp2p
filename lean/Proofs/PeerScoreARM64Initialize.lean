import Proofs.PeerScoreARM64Compare
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def initializeEvents (c : Call)  : List Observation :=
  [(c.base+28,[]),
   (c.base+32,[]),
   (c.base+36,[.read (c.a.now+0) 8]),
   (c.base+40,[]),
   (c.base+44,[]),
   (c.base+48,[]),
   (c.base+52,[.read (c.a.state+920) 8])]

theorem initializeScore (e : Boundary c s) (h : At c s t (c.base+28))
    (in0 : t.readReg64 .x0 = c.a.state)
    (in1 : t.readReg64 .x1 = c.a.peer)
    (in2 : t.readReg64 .x2 = c.a.now)
    (in3 : t.readReg64 .x3 = c.a.output) :
    ∃ u, Segment c.base t (initializeEvents c) u ∧ At c s u (c.base+56) ∧
      u.mem = t.mem ∧
      u.readReg64 .x27 = c.a.state ∧
      u.readReg64 .x19 = c.a.peer ∧
      u.readReg64 .x23 = c.a.q.now ∧
      u.readReg64 .x26 = c.a.output ∧
      u.readReg64 .x0 = c.a.peer ∧
      u.readReg64 .x9 = c.a.q.scoring ∧
      u.readVReg64 16 = 0 := by
  have image := loaded e h.frame
  have perm9 := h.frame.canRead e (show c.a.readable c.a.now 8 from .inr ⟨rfl,rfl⟩)
  have val9 := h.frame.wordAt e (show c.a.readable c.a.now 8 from .inr ⟨rfl,rfl⟩)
  have data9 := val9.trans e.inputs.now
  have perm13 := h.frame.canRead e (e.geometry.headerRead (k:=920) (by decide))
  have val13 := h.frame.wordAt e (e.geometry.headerRead (k:=920) (by decide))
  have data13 := val13.trans e.inputs.scoring
  let path : List (Fin 139) := [7, 8, 9, 10, 11, 12, 13]
  let u := roll c.base t path
  try simp [word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29] at in0 in1 in2 in3 perm9 data9 perm13 data13
  have proof : Located c.base t path ∧ trace c.base t path = initializeEvents c ∧
      u.status = .Running ∧ u.pc = c.base+56 ∧ u.sp = c.frame ∧ u.mem = t.mem ∧
      kept t u ∧
      u.readReg64 .x27 = c.a.state ∧
      u.readReg64 .x19 = c.a.peer ∧
      u.readReg64 .x23 = c.a.q.now ∧
      u.readReg64 .x26 = c.a.output ∧
      u.readReg64 .x0 = c.a.peer ∧
      u.readReg64 .x9 = c.a.q.scoring ∧
      u.readVReg64 16 = 0 := by
    simp [u,path,trace,Located,roll,r64,address,State.setPC,State.setMem,State.writeReg64,State.setPState,
    RegFile.write,State.orFpsr,State.writeVReg64,State.writeVReg128,VRegFile.write,
    kept,retained,ScoreMeshLeave.ARM64.retained,ambient,logic,
    word,BitVec.add_assoc,peek,poke,imageAt,State.readReg64,RegFile.read,State.spAligned,
    State.readVReg64,State.readVReg128,VRegFile.read,
    Reg.lr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x18,
    Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x23,Reg.x24,Reg.x25,Reg.x26,Reg.x27,Reg.x28,Reg.x29,
      initializeEvents,image,h.ipAt,h.stack,h.live,in0,in1,in2,in3,perm9,data9,perm13,data13,OnStreamClose.ARM64.compare_z,VarintLength.ARM64.compare_carry,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
    all_goals try
      intro j lo hi
      have excl : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
          j ≠ 0#5 ∧ j ≠ 1#5 ∧ j ≠ 7#5 ∧ j ≠ 16#5 ∧ j ≠ 17#5 := by decide
      obtain ⟨ne0,ne1,ne7,ne16,ne17⟩ := excl j lo hi
      simp [ne0,ne1,ne7,ne16,ne17]
  obtain ⟨loc,tr,live,pc,sp,mem,keep,out⟩ := proof
  have atEnd : At c s u (c.base+56) :=
    ⟨⟨live,by rw [mem];exact h.frame,h.keep.trans keep,by rw [mem];exact h.saved⟩,pc,sp⟩
  exact ⟨u,tr ▸ loc.run,atEnd,mem,out⟩

end Libp2p.PeerScore.ARM64
