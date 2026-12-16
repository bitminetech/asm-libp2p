import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Delivery} {rs : List Delivery}


theorem start (e : CallBoundary b s q) (h : AtPC s t (b+12) (spills s))
    (a : input t = input s) :
    ∃ u, Segment b t (initTrace b s) u ∧
      AtPC s u (b+36) (started s q.cfg) ∧ u.readReg64 .x2 = first (input s) ∧
      u.readReg64 .x4 = word q.rows.length ∧ u.fpsr = t.fpsr := by
  obtain ⟨ip,live,stk,env,regs,fp,mem,vec⟩ := h
  have st : Saved s q (spills s) := unchanged _ _
  have d1 := packed st 24 (word q.cfg.topic) (by decide)
  have g1 := (full st).2.2.1 _ _ |>.trans (e.stack 48 (by decide)).2
  have g2 := (full d1).2.2.1 _ _ |>.trans (e.stack 56 (by decide)).2
  have im := loaded e (full st)
  have im1 := loaded e (full d1)
  have r0 := (full st).2.1 _ _ e.requestRead.1
  have r1 := (full st).2.1 _ _ e.requestRead.2
  have topic : (spills s).read64 (input s) = word q.cfg.topic := by
    refine (kept (full st) ?_).trans e.header.1
    intro x z hx
    apply (e.separate x hx).2.2.2
    apply subrange 0 (show 0+8 ≤ 48 by decide)
    simpa [word] using z
  have count : (spills s).read64 (input s+8) = word q.rows.length := by
    refine (kept (full st) ?_).trans e.header.2
    intro x z hx
    exact (e.separate x hx).2.2.2 (subrange 8 (by decide) z)
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,ScoreInvalid.ARM64.ptr,ScoreInvalid.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5] at ip live stk fp mem sp a g1 g2 im im1 r0 r1 topic count
  have context := env
  simp [contextState,ambient,stk,live,frame,BitVec.sub_eq_add_neg] at context
  let path : List (Fin 25) := [3, 4, 5, 6, 7, 8]
  have all : Located b t path ∧ trace b t path = initTrace b s ∧
      AtPC s (roll b t path) (b+36) (started s q.cfg) ∧ (roll b t path).readReg64 .x2 = first (input s) ∧ (roll b t path).readReg64 .x4 = word q.rows.length ∧ (roll b t path).fpsr = t.fpsr := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,ScoreInvalid.ARM64.ptr,ScoreInvalid.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,
      ip,live,stk,fp,mem,sp,Kept,AtPC,contextState,ambient,context,a,g1,g2,im,im1,r0,r1,topic,count,initTrace,first,started,initRequest]
    repeat' apply And.intro
    all_goals first | exact vec | exact env | skip
    all_goals
      intro i hi h29 h30 h31
      have prev := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at prev
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,prev,
        keepSmall hi 0#5 (by decide), keepSmall hi 1#5 (by decide), keepSmall hi 2#5 (by decide), keepSmall hi 3#5 (by decide), keepSmall hi 4#5 (by decide), keepSmall hi 5#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ScoreRejected.ARM64
