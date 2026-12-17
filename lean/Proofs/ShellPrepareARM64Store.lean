import Proofs.ShellPrepareARM64Failure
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


theorem stored {x y : Bool} (e : Boundary b s) (ready : Ready b u (fd s) (requestPtr s))
    (w : Waiting s u) (reply : Reply u v rc err x y last) :
    ∃ t, Single b v (store b s) t ∧ Closing b s rc t := by
  have h : Saved s v.mem := by rw [reply.memory];exact w.saved
  have im := loaded e h.1
  have keep := retain w.kept reply.kept
  have pc := reply.resume.trans ready.resume
  have live := reply.live
  have result := reply.result
  have stack := reply.stack.trans w.stack
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have rp := h.1.2.1 _ _ (e.stack 8 (by decide)).1
  have op := (h.1.2.2.1 _ _).trans e.outW
  have dst := h.2.2.1
  simp [word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at pc stack result al rp op dst
  obtain ⟨k,vec,tls⟩ := keep
  simp [State.readReg64,RegFile.read,State.readVReg128] at k vec
  have all : ∃ t, Single b v (store b s) t ∧ t.pc = b+104 ∧ t.status = .Running ∧
      t.sp = frame s ∧ Retained s t ∧ t.mem = v.mem.write64 (output s) (rc.setWidth 64) := by
    apply execute (xs:=[23,24,25])
    simp [store,Retained,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,requestPtr,output,resume,child,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,pc,live,im,stack,result,al,rp,op,dst,tls]
    refine ⟨?_,vec⟩
    intro i lo hi
    have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
    have h9 : i ≠ 9#5 := by intro hz;subst i;revert lo hi;decide
    simp [RegFile.write,h0,h9,k i lo hi]
  obtain ⟨t,g,p,l,st,k',mem⟩ := all
  refine ⟨t,g,p,l,st,k',?_,?_⟩
  · rw [mem]
    exact h.next e ((Stable.refl _ _).word (fun _ hit => .inr hit))
  · rw [mem];exact readWordWrite _ _ _

end Libp2p.ShellPrepare.ARM64
