import Proofs.ShellAcceptOneARM64MacOSLaunch
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}


theorem sentinel (fd : Word) : fd + 1 = 0 ↔ fd = invalid := by
  constructor
  · intro h
    have q := congrArg (fun x : Word => x - 1) h
    simpa [invalid,BitVec.sub_eq_add_neg,BitVec.add_assoc] using q
  · rintro rfl;decide

def admitPath : List (Fin 28) := [5, 6, 7, 8, 9, 10, 11, 12]

theorem admitHandle (e : Boundary τ b s) (h : Resumed snapshot τ s v (openRet b))
    (test : returned v ≠ invalid) :
    ∃ u, Single b v (admitTrace b s) u ∧ AtSetup snapshot τ b s u (returned v) := by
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
  have st := h.saved.store e (returned v)
  have im1 := loaded e st.1.1
  change HasImage b (v.mem.write64 (context s) (returned v)) at im1
  have w0 := (h.saved.1.2.2.1 _ _).trans e.contextW
  have branch : returned v + 1 ≠ 0 := mt (sentinel _).mp test
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,returned] at start stack savedCtx slotR align im1 w0 branch test
  have all : ∃ u, Single b v (admitTrace b s) u ∧
      u.pc = SetupPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem.write64 (context s) (returned v) ∧ u.readReg64 .lr = SetupRet b ∧
      u.readReg64 .x0 = context s ∧ u.readReg64 .x1 = context s+40 := by
    apply execute (xs:=admitPath)
    simp [admitPath,admitTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,sentinel,returned,test,im1,w0,branch]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,arg,out⟩ := all
  have stored : Stored snapshot τ s u.mem (returned v) := by
    rw [hm]
    exact st
  exact ⟨u,g,hp,hl,hk,hs,stored,arg,hr,out⟩

def rejectPath : List (Fin 28) := [5, 6, 7, 8, 9, 16]

theorem rejectHandle (e : Boundary τ b s) (h : Resumed snapshot τ s v (openRet b))
    (test : returned v = invalid) :
    ∃ u, Single b v (rejectTrace b s) u ∧ Waiting snapshot τ s u (errorPC b) (errorRet b) ∧ u.mem.read64 (context s) = invalid := by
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
  have st := h.saved.store e (returned v)
  have im1 := loaded e st.1.1
  change HasImage b (v.mem.write64 (context s) (returned v)) at im1
  have w0 := (h.saved.1.2.2.1 _ _).trans e.contextW
  rw [test] at im1
  have branch : invalid + 1 = 0 := by decide
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,returned] at start stack savedCtx slotR align im1 w0 branch test
  have all : ∃ u, Single b v (rejectTrace b s) u ∧
      u.pc = errorPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem.write64 (context s) (returned v) ∧ u.readReg64 .lr = errorRet b := by
    apply execute (xs:=rejectPath)
    simp [rejectPath,rejectTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,sentinel,returned,test,im1,w0,branch]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr⟩ := all
  have stored : Stored snapshot τ s u.mem (returned v) := by
    rw [hm]
    exact st
  exact ⟨u,g,⟨hp,hl,hk,hs,stored.1,hr⟩,stored.2.trans test⟩

end Libp2p.ShellAcceptOne.ARM64.MacOS
