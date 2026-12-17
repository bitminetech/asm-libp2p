import Proofs.ShellAcceptOneARM64MacOSNative
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code}

def launchPath : List (Fin 28) := [0, 1, 2, 3, 4]

theorem launch (e : Boundary τ b s) :
    ∃ u, Single b s (launchTrace b s) u ∧ SocketReady b u (request (listener s) (peerPtr s) (lengthPtr s)) ∧ Waiting s.mem τ s u (openPC b) (openRet b) := by
  have ok := startSaved e
  have im := loaded e ok.1
  have familyRead : (saved s).read64 (context s) = listener s :=
    (saveOK s).read64 fun j hj => (e.independent _ ⟨⟨j,hj⟩,rfl⟩).1
  have al := PeerEvict.ARM64.spAlignedOf s e.stackAlignment
  have sp := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have im1 := loaded e (widen (pairOK s) (fun _ hit => Or.inl hit))
  have w0 := (e.stack 0 (by decide)).2
  have w8 := (e.stack 8 (by decide)).2
  have w16 := ((pairOK s).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have r0 := ok.1.2.1 _ _ e.contextR
  simp [frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,saved,savedPair,listener] at im familyRead al sp im1 w0 w8 w16 r0
  have all : ∃ u, Single b s (launchTrace b s) u ∧
      u.pc = openPC b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = saved s ∧ u.readReg64 .lr = openRet b ∧
      u.readReg64 .x0 = listener s ∧ u.readReg64 .x1 = peerPtr s ∧ u.readReg64 (.gpr 2) = lengthPtr s := by
    apply execute (xs:=launchPath)
    simp [launchPath,launchTrace,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      frame,context,slot,word,BitVec.sub_eq_add_neg,BitVec.add_assoc,openPC,openRet,errorPC,errorRet,closePC,closeRet,exitPC,SetupPC,SetupRet,word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      saved,savedPair,e.code,e.start,e.running,listener,im,familyRead,peerPtr,lengthPtr,al,sp,im1,w0,w8,w16,r0]
    intro j lo hi
    have g0 : j ≠ 0#5 := by intro hz;subst j;revert lo hi;decide
    have g1 : j ≠ 1#5 := by intro hz;subst j;revert lo hi;decide
    have g2 : j ≠ 2#5 := by intro hz;subst j;revert lo hi;decide
    have g29 : j ≠ 29#5 := by intro hz;subst j;revert lo hi;decide
    have g30 : j ≠ 30#5 := by intro hz;subst j;revert lo hi;decide
    simp [RegFile.write,g0,g1,g2,g29,g30]
  obtain ⟨u,g,hp,hl,hk,hs,hm,hr,h0,h1,h2⟩ := all
  have h : Waiting s.mem τ s u (openPC b) (openRet b) :=
    ⟨hp,hl,hk,hs,by rw [hm];exact ok,hr⟩
  have length : u.mem.read64 (lengthPtr s) = 128 := by
    have peer := h.saved.2.2.2.2
    have stable : Stable (fun p => ¬peerArea s p) s.mem u.mem := by
      refine ⟨h.saved.1.1,h.saved.1.2.1,h.saved.1.2.2.1,?_⟩
      exact fun p hp => peer p (Classical.byContradiction hp)
    refine Eq.trans ?_ e.size
    exact stable.read64 fun j hj outside => outside (.inr ⟨⟨j,hj⟩,rfl⟩)
  refine ⟨u,g,⟨h.native e e.openCode,h0,h1,h2,length,?_⟩,h⟩
  exact ⟨(h.saved.1.2.2.1 _ _).trans e.addressW,h.saved.1.2.1 _ _ e.lengthR,(h.saved.1.2.2.1 _ _).trans e.lengthW⟩

end Libp2p.ShellAcceptOne.ARM64.MacOS
