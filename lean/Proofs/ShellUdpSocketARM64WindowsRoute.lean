import Proofs.ShellUdpSocketARM64WindowsOpen
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

def acceptPath : List (Fin 29) := [13, 14, 15]

theorem acceptSetup (e : Boundary b s) (h : Resumed s v (SetupRet b))
    (value : v.mem.read64 (context s) = fd) (test : v.readReg64 .x0 = 0) :
    ∃ u, Single b v (acceptTrace b s) u ∧ AtReset b s u fd := by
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
  have stored : Stored s v.mem fd := ⟨h.saved,value⟩
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at start stack savedCtx slotR align test
  have all : ∃ u, Single b v (acceptTrace b s) u ∧
      u.pc = ResetPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem ∧ u.readReg64 .lr = ResetRet b ∧ u.readReg64 .x0 = context s := by
    apply execute (xs:=acceptPath)
    simp [acceptPath,acceptTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,test]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,arg⟩ := all
  have keep : Stored s u.mem fd := by
    rw [hm]
    exact stored
  exact ⟨u,g,hp,hl,hk,hs,keep,arg,hr⟩

def denyPath : List (Fin 29) := [13, 17]

theorem denySetup (e : Boundary b s) (h : Resumed s v (SetupRet b))
    (value : v.mem.read64 (context s) = fd) (test : v.readReg64 .x0 ≠ 0) :
    ∃ u, Single b v (denyTrace b s) u ∧ Waiting s u (errorPC b) (errorRet b) ∧ u.mem.read64 (context s) = fd := by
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
  have stored : Stored s v.mem fd := ⟨h.saved,value⟩
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at start stack savedCtx slotR align test
  have all : ∃ u, Single b v (denyTrace b s) u ∧
      u.pc = errorPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem ∧ u.readReg64 .lr = errorRet b := by
    apply execute (xs:=denyPath)
    simp [denyPath,denyTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP,test]
    refine ⟨?_,heldVec⟩
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g9 : j ≠ 9#5 := by intro hz;subst j;revert lo hi;decide
    have g10 : j ≠ 10#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g9,g10,g30]
    exact heldReg j lo hi
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr⟩ := all
  have keep : Stored s u.mem fd := by
    rw [hm]
    exact stored
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1,hr⟩,keep.2⟩

def ignorePath : List (Fin 29) := [16]

theorem ignoreSetup (e : Boundary b s) (h : Resumed s v (ResetRet b))
    (value : v.mem.read64 (context s) = fd) :
    ∃ u, Single b v (ignoreTrace b s) u ∧ Resumed s u (exitPC b) ∧ u.mem.read64 (context s) = fd := by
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
  have stored : Stored s v.mem fd := ⟨h.saved,value⟩
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at start stack savedCtx slotR align
  have all : ∃ u, Single b v (ignoreTrace b s) u ∧
      u.pc = exitPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem := by
    apply execute (xs:=ignorePath)
    simp [ignorePath,ignoreTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      alive,im,start,stack,savedCtx,slotR,align,heldVec,heldTP]
    exact ⟨heldReg,heldVec⟩
  obtain ⟨u,g,hp,hl,hk,hs,hm⟩ := all
  have keep : Stored s u.mem fd := by
    rw [hm]
    exact stored
  exact ⟨u,g,⟨hp,hl,hk,hs,keep.1⟩,keep.2⟩

end Libp2p.ShellUdpSocket.ARM64.Windows
