import Proofs.ShellPollWindowsARM64Returned
import Proofs.PeerEvictARM64Memory
import Models.ShellPollWindowsARM64Contract
namespace Libp2p.ShellPollWindows.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u v : State} {m n : Memory} {rc : BitVec 32}

def sleeping : List (Fin 16) := [6,7,8]

theorem sleepCall (e : Boundary b s) (h : Returned s v) (pc : v.pc = b+24)
    (negative : (v.readReg64 .x0).getLsbD 31 = true) :
    ∃ w, Segment b v (fallback b s) w ∧ DelayReady b w (initial s).timeout ∧
      ∀ y, Native w y (fun _ => False) → Returned s y ∧ y.pc = b+36 ∧
        (∀ a, y.mem.cells a = v.mem.cells a) := by
  have ok := h.frameOK
  have im := loaded e ok
  have ms := (h.slot e 16 (by decide)).trans (stackValues s).2.2.1
  have g := ok.2.1 _ _ (e.stack 16 (by decide)).1
  have al := spAlignedOf ({s with sp := frame s} : State) (geometry e)
  have stack := h.stack
  have on := h.live
  have bit : (v.readReg64 .x0)[31] = true := negative
  simp [word,frame,countPtr,timeoutPtr,output,request,initial,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1] at bit al ms g stack pc
  let w := roll b v sleeping
  have all : Located b v sleeping ∧ trace b v sleeping = fallback b s ∧
      w.pc = delay b ∧ w.status = .Running ∧ w.readReg64 .x0 = (initial s).timeout ∧
      w.sp = frame s ∧ w.mem = v.mem ∧ w.readReg64 .lr = b+36 ∧ Kept v w := by
    simp [w,sleeping,fallback,delay,Kept,State.readVReg128,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,word,frame,countPtr,timeoutPtr,output,request,initial,BitVec.sub_eq_add_neg,BitVec.add_assoc,
      State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,
      im,g,bit,on,pc,ms,al,stack]
    intro i lo hi
    have h0 : i ≠ 0#5 := by intro hz;subst i;revert lo hi;decide
    have h30 : i ≠ 30#5 := by intro hz;subst i;revert lo hi;decide
    simp [RegFile.write,h0,h30]
  obtain ⟨loc,tr,dest,live,time,sp,mem,lr,keep⟩ := all
  refine ⟨w,tr ▸ loc.run,⟨dest,live,?_,?_,time,lr⟩,?_⟩
  · rw [mem,dest]
    simpa only [Memory.canExec,Memory.allPerm,ok.1] using e.delayCode
  · rw [sp];exact geometry e
  intro y reply
  have cell (a) : y.mem.cells a = v.mem.cells a := by rw [reply.changes a (by simp),mem]
  refine ⟨⟨reply.live,reply.stack.trans sp,?_,?_,?_,?_⟩,reply.resume.trans lr,cell⟩
  · intro i lo hi ne
    have n : i ≠ 31#5 := by intro hz;subst i;revert lo hi;decide
    have eq := (reply.keep.1 i lo hi).trans (keep.1 i lo hi)
    exact Eq.trans (by simpa [State.readReg64,RegFile.read,n] using eq) (h.gprs i lo hi ne)
  · intro i lo hi
    rw [reply.keep.2.1 i lo hi,keep.2.1 i lo hi,h.vectors i lo hi]
  · exact reply.keep.2.2.trans (keep.2.2.trans h.tls)
  · have a : Stable (changed (initial s)) v.mem y.mem := by
      rw [← mem]
      exact ⟨reply.perms,reply.reads,reply.writes,fun x _ => reply.changes x (by simp)⟩
    exact thenWrite h.native a

end Libp2p.ShellPollWindows.ARM64
