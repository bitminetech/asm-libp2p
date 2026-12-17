import Proofs.ShellPrepareARM64First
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


def again : List (Fin 30) := [8,9,10,11,12,13]

theorem another (e : Boundary b s) (h : Returned b s true 0 v) :
    ∃ u, Single b v (leading b s false) u ∧ AtCall b s false u := by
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
  have all : ∃ u, Single b v (leading b s false) u ∧
      u.pc = child b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = v.mem ∧
      ShellFcntl.ARM64.socketPtr u = requestPtr s ∧ ShellFcntl.ARM64.commandPtr u = requestPtr s+24 ∧
      ShellFcntl.ARM64.valuePtr u = requestPtr s+32 ∧ ShellFcntl.ARM64.output u = output s ∧
      u.readReg64 .lr = b+56 := by
    apply execute (xs:=again)
    simp [again,leading,checkFirst,more,Retained,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,ShellFcntl.ARM64.socketPtr,ShellFcntl.ARM64.commandPtr,ShellFcntl.ARM64.valuePtr,ShellFcntl.ARM64.output,State.readVReg128,stack,pc,live,im,al,r0,r1,r2,arg,dst,out,tls]
    refine ⟨?_,vec⟩
    intro i lo hi
    have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
    have h1 : i ≠ 1#5 := by intro hz;subst i;revert lo hi;decide
    have h2 : i ≠ 2#5 := by intro hz;subst i;revert lo hi;decide
    have h3 : i ≠ 3#5 := by intro hz;subst i;revert lo hi;decide
    have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
    have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
    simp [RegFile.write,h0,h1,h2,h3,h9,h30,keep i lo hi]
  obtain ⟨u,seg,pc',live',keep',stack',mem,arg,cmd,val,dst,ret⟩ := all
  refine ⟨u,seg,pc',live',keep',stack',?_,arg,cmd,val,dst,ret⟩
  rw [mem]
  exact h.saved

end Libp2p.ShellPrepare.ARM64
