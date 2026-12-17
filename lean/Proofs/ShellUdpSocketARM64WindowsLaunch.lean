import Proofs.ShellUdpSocketARM64WindowsNative
namespace Libp2p.ShellUdpSocket.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

def launchPath : List (Fin 29) := [0, 1, 2, 3, 4, 5, 6]

theorem launch (e : Boundary b s) :
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request .windows (family s)) ∧ Waiting s u (openPC b) (openRet b) := by
  have ok := startSaved s
  have im := loaded e ok.1
  have familyRead : (saved s).read64 (context s) = family s :=
    (saveOK s).read64 fun j hj => (e.independent _ ⟨⟨j,hj⟩,rfl⟩).1
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have sp := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have im1 := loaded e (widen (pairOK s) (fun _ hit => Or.inl hit))
  have w0 := (e.stack 0 (by decide)).2
  have w8 := (e.stack 8 (by decide)).2
  have w16 := ((pairOK s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have r0 := ok.1.2.1 _ _ e.contextR
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,savedPair,family] at im familyRead al sp im1 w0 w8 w16 r0
  have all : ∃ u, Single b s (launchTrace b s) u ∧
      u.pc = openPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = saved s ∧ u.readReg64 .lr = openRet b ∧
      u.readReg64 .x0 = family s ∧ u.readReg64 .x1 = 2 ∧ u.readReg64 (.gpr 2) = 17 := by
    apply execute (xs:=launchPath)
    simp [launchPath,launchTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,ResetPC,ResetRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      saved,savedPair,e.code,e.start,e.running,family,im,familyRead,al,sp,im1,w0,w8,w16,r0]
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
    have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g2,g29,g30]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,h0,h1,h2⟩ := all
  have h : Waiting s u (openPC b) (openRet b) :=
    ⟨hp,hl,hk,hs,by rw [hm];exact ok,hr⟩
  exact ⟨u,g,⟨h.native e e.openCode,h0,h1,h2⟩,h⟩

end Libp2p.ShellUdpSocket.ARM64.Windows
