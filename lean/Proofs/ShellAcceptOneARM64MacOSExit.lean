import Proofs.ShellAcceptOneARM64MacOSCapture
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {τ : Word} {b : Word} {s t u v : State} {m n : Memory} {fd : Word} {err : Code} {snapshot : Memory}

def exitPath : List (Fin 28) := [25, 26, 27]

theorem close (e : Boundary τ b s) (h : Resumed snapshot τ s v (exitPC b)) :
    ∃ t, Single b v (exitTrace b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧ t.mem = v.mem := by
  have keep := h.keep.1
  have vec := h.keep.2.1
  have tls := h.keep.2.2
  simp [State.readReg64,RegFile.read,State.readVReg128] at keep vec
  have im := loaded e h.saved.1
  have pc := h.pc
  have stack := h.stack
  have al := PeerEvict.ARM64.spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r0 := h.saved.1.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := h.saved.1.2.1 _ _ (e.stack 8 (by decide)).1
  have fp := h.saved.2.2.1
  have lr := h.saved.2.2.2.1
  simp [word,frame,exitPC,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at pc stack al r0 r1 fp lr
  apply execute (xs:=exitPath)
  simp [exitPath,exitTrace,Preserved,Kept,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,exitPC,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
    pc,stack,im,r0,r1,fp,lr,al,tls,h.live]
  refine ⟨?_,vec⟩
  intro i lo hi
  by_cases h29 : i = 29#5
  · subst i; simp
  have lt : i.toNat ≤ 28 := by
    have ne : i.toNat ≠ 29 := by
      intro eq
      exact h29 (BitVec.eq_of_toNat_eq eq)
    omega
  have h30 : i ≠ 30#5 := by intro hz;subst i;revert hi;decide
  have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo;decide
  simp [RegFile.write,h29,h30,h0,keep i lo lt]

end Libp2p.ShellAcceptOne.ARM64.MacOS
