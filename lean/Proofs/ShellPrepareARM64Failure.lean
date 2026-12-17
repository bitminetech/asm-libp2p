import Proofs.ShellPrepareARM64Exit
import Proofs.PeerEvictARM64Memory
import Models.ShellPrepareARM64Contract
namespace Libp2p.ShellPrepare.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


theorem failure (e : Boundary b s) (h : Returned b s first rc v) (nz : rc ≠ 0) :
    ∃ u, Single b v (if first then checkFirst b s else checkSecond b s) u ∧ Closing b s rc u := by
  have ne : rc.setWidth 64 ≠ 0#64 := by
    intro eq
    apply nz
    simpa using congrArg (BitVec.setWidth 32) eq
  have h0 := h.saved.1
  have im := loaded e h0
  have stack := h.stack
  have pc := h.pc
  have live := h.live
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have r0 := h0.2.1 _ _ (e.stack 0 (by decide)).1
  have r1 := h0.2.1 _ _ (e.stack 8 (by decide)).1
  have r2 := h0.2.1 _ _ e.outR
  have arg := h.saved.2.1
  have dst := h.saved.2.2.1
  have out := h.result
  simp [word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at stack pc al r0 r1 r2 arg dst out
  have keep := h.kept.1
  have vec := h.kept.2.1
  have tls := h.kept.2.2
  simp [State.readReg64,RegFile.read,State.readVReg128] at keep vec
  have all : ∃ u, Single b v (if first then checkFirst b s else checkSecond b s) u ∧
      u.pc = b+104 ∧ u.status = .Running ∧ u.sp = frame s ∧ Retained s u ∧ u.mem = v.mem := by
    cases first <;> simp at pc
    · apply execute (xs:=[14,15,16])
      simp [checkSecond,Retained,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,State.readVReg128,stack,pc,live,im,al,r0,r1,r2,arg,dst,out,tls,ne]
      refine ⟨?_,vec⟩
      intro i lo hi
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
      have h3 : i ≠ 3#5 := by intro hz;subst i;revert lo hi;decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
      simp [RegFile.write,h0,h3,h9,keep i lo hi]
    · apply execute (xs:=[8,9,10])
      simp [checkFirst,Retained,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,State.readVReg128,stack,pc,live,im,al,r0,r1,r2,arg,dst,out,tls,ne]
      refine ⟨?_,vec⟩
      intro i lo hi
      have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
      have h3 : i ≠ 3#5 := by intro hz;subst i;revert lo hi;decide
      have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
      simp [RegFile.write,h0,h3,h9,keep i lo hi]
  obtain ⟨u,g,p,l,st,k,m⟩ := all
  exact ⟨u,g,p,l,st,k,m.symm ▸ h.saved,by rw [m];exact h.result⟩

end Libp2p.ShellPrepare.ARM64
