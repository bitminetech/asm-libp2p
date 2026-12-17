import Proofs.ShellPrepareARM64Control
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

theorem execute {xs : List (Fin 30)} {es : List Observation} {post : State → Prop}
    (h : Located b v xs ∧ trace b v xs = es ∧ post (roll b v xs)) :
    ∃ u, Single b v es u ∧ post u := by
  obtain ⟨l,tr,o⟩ := h
  subst es
  exact ⟨_,⟨l.run,fun _ g => segment_unique g l.run rfl⟩,o⟩

def outbound : List (Fin 30) := [0,1,2,3,4,5,6,7]

theorem start (e : Boundary b s) :
    ∃ u, Single b s (leading b s true) u ∧ AtCall b s true u := by
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have im := loaded e (wide (pairOK s))
  have im' := loaded e (wide (saveOK s))
  have g0 := (e.stack 16 (by decide)).2
  have g1 := (e.stack 24 (by decide)).2
  have g2 := ((pairOK s).2.2.1 _ _).trans (e.stack 0 (by decide)).2
  have g3 := ((pairOK s).2.2.1 _ _).trans (e.stack 8 (by decide)).2
  simp [saved,savedPair,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at al sp im im' g0 g1 g2 g3
  have all : ∃ u, Single b s (leading b s true) u ∧
      u.pc = child b ∧ u.status = .Running ∧ Retained s u ∧
      u.sp = frame s ∧ u.mem = saved s ∧
      ShellFcntl.ARM64.socketPtr u = requestPtr s ∧ ShellFcntl.ARM64.commandPtr u = requestPtr s+8 ∧
      ShellFcntl.ARM64.valuePtr u = requestPtr s+16 ∧ ShellFcntl.ARM64.output u = output s ∧
      u.readReg64 .lr = b+32 := by
    apply execute (xs:=outbound)
    simp [outbound,leading,beginCall,Retained,State.readVReg128,saved,savedPair,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,ShellFcntl.ARM64.socketPtr,ShellFcntl.ARM64.commandPtr,ShellFcntl.ARM64.valuePtr,ShellFcntl.ARM64.output,
      e.code,e.start,e.running,im,im',g0,g1,g2,g3,al,sp]
    intro i lo hi
    have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
    have h1 : i ≠ 1#5 := by intro hz;subst i;revert lo hi;decide
    have h2 : i ≠ 2#5 := by intro hz;subst i;revert lo hi;decide
    have h3 : i ≠ 3#5 := by intro hz;subst i;revert lo hi;decide
    have h29 : i ≠ 29#5 := by intro hz;subst i;revert lo hi;decide
    have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
    simp [RegFile.write,h0,h1,h2,h3,h29,h30]
  obtain ⟨u,seg,pc',live',keep',stack',mem,arg,cmd,val,dst,ret⟩ := all
  refine ⟨u,seg,pc',live',keep',stack',?_,arg,cmd,val,dst,ret⟩
  rw [mem]
  exact startSaved s

end Libp2p.ShellPrepare.ARM64
