import Proofs.ShellAcceptOneARM64WindowsRoute
namespace Libp2p.ShellAcceptOne.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}

def abandonPath : List (Fin 24) := [13, 14, 15, 16, 17, 18, 19]

theorem abandonHandle (e : Boundary b s) (h : Resumed snapshot s v (errorRet b))
    (value : v.mem.read64 (context s) = invalid)
    (reply : ErrorReply t v err) :
    ∃ u, Single b v (abandonTrace b s) u ∧ Resumed snapshot s u (exitPC b) ∧ u.mem.read64 (context s) = (failed err).result := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  have align := PeerEvict.ARM64.spAlignedOf v (by rw [h.stack];exact geometry e)
  unfold State.spAligned at align
  rw [h.stack] at align
  have slotR := h.saved.1.2.1 _ _ (e.stack 16 (by decide)).1
  obtain ⟨heldReg,heldVec,heldTP⟩ := h.keep
  simp [State.readReg64,RegFile.read] at heldReg
  simp [State.readVReg128] at heldVec
  have st := h.saved.store e (-(err.setWidth 64))
  have im1 := loaded e st.1.1
  have error := reply.2
  have r0 := h.saved.1.2.1 _ _ e.contextR
  have w0 := (h.saved.1.2.2.1 _ _).trans e.contextW
  have branch : invalid + 1 = 0 := by decide
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at start stack savedCtx slotR align im1 r0 w0 value error branch
  have all : ∃ u, Single b v (abandonTrace b s) u ∧
      u.pc = exitPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem.write64 (context s) (-(err.setWidth 64)) := by
    apply execute (xs:=abandonPath)
    simp [abandonPath,abandonTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,im1,r0,w0,value,error,branch]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm⟩ := all
  have keep : Stored snapshot s u.mem (-(err.setWidth 64)) := by
    rw [hm]
    exact st
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1⟩,keep.2⟩

def releasePath : List (Fin 24) := [13, 14, 15, 16, 17, 18, 19, 20]

theorem releaseHandle (e : Boundary b s) (h : Resumed snapshot s v (errorRet b))
    (value : v.mem.read64 (context s) = fd) (valid : fd ≠ invalid)
    (reply : ErrorReply t v err) :
    ∃ u, Single b v (releaseTrace b s) u ∧ Waiting snapshot s u (closePC b) (closeRet b) ∧ u.readReg64 .x0 = fd ∧ u.mem.read64 (context s) = (failed err).result := by
  have alive := h.live
  have im := loaded e h.saved.1
  have start := h.pc
  have stack := h.stack
  have savedCtx := h.saved.2.1
  have align := PeerEvict.ARM64.spAlignedOf v (by rw [h.stack];exact geometry e)
  unfold State.spAligned at align
  rw [h.stack] at align
  have slotR := h.saved.1.2.1 _ _ (e.stack 16 (by decide)).1
  obtain ⟨heldReg,heldVec,heldTP⟩ := h.keep
  simp [State.readReg64,RegFile.read] at heldReg
  simp [State.readVReg128] at heldVec
  have st := h.saved.store e (-(err.setWidth 64))
  have im1 := loaded e st.1.1
  have error := reply.2
  have r0 := h.saved.1.2.1 _ _ e.contextR
  have w0 := (h.saved.1.2.2.1 _ _).trans e.contextW
  have branch : fd + 1 ≠ 0 := mt (sentinel _).mp valid
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at start stack savedCtx slotR align im1 r0 w0 value error branch
  have all : ∃ u, Single b v (releaseTrace b s) u ∧
      u.pc = closePC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem.write64 (context s) (-(err.setWidth 64)) ∧ u.readReg64 .lr = closeRet b ∧ u.readReg64 .x0 = fd := by
    apply execute (xs:=releasePath)
    simp [releasePath,releaseTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,im1,r0,w0,value,error,branch]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,arg⟩ := all
  have keep : Stored snapshot s u.mem (-(err.setWidth 64)) := by
    rw [hm]
    exact st
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1,hr⟩,arg,keep.2⟩

end Libp2p.ShellAcceptOne.ARM64.Windows
