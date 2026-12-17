import Proofs.ShellPollWindowsX86_64Returned
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPollWindows.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {rc : BitVec 32}

def sleeping : List (Fin 18) := [7,8,9,10]

theorem sleepCall (e : Boundary r b s) (h : Returned s v) (pc : v.rip = b+28)
    (negative : (v.regs.rax.setWidth 32).getLsbD 31 = true) :
    ∃ w, Segment r b v (fallback b s) w ∧ DelayReady r b w (initial s).timeout ∧
      ∀ y, Native w y (fun _ => False) → Returned s y ∧ y.rip = b+42 ∧
        Stable (privateBytes s) v.mem y.mem := by
  have im := loaded e h.frameOK
  have ms := (h.slot e 40 (by decide) (by decide) (.inr rfl)).trans (stackValues s).2
  have target := e.delayTarget
  have stack := h.stack
  have on := h.live
  have flag := signFlag v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
  rw [negative] at flag
  have retOk := readStored v.mem (link s) (b+42)
  simp [word,link,frame,delay,initial,request,timeoutPtr,BitVec.sub_eq_add_neg,
    BitVec.add_assoc] at ms stack target retOk pc flag
  let w := roll v sleeping
  have all : Located b v sleeping ∧ trace v sleeping = fallback b s ∧
      w.rip = delay b ∧ w.ms = none ∧ w.regs.rcx = (initial s).timeout ∧
      w.regs.rsp = link s ∧ w.mem = v.mem.writeSize .q (link s) (b+42) ∧
      ret w = b+42 ∧ Kept v w := by
    simp [w,sleeping,fallback,delay,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,countPtr,timeoutPtr,output,request,initial,ret,word,api,BitVec.sub_eq_add_neg,im,on,pc,ms,flag,stack,target,retOk]
  obtain ⟨loc,tr,dest,live,time,sp,mem,lr,keep⟩ := all
  refine ⟨w,?_,⟨callReady e dest live sp e.delayCode lr,time⟩,?_⟩
  · rw [← tr]
    apply loc.run e.code
    rw [tr]
    simp [fallback,permits,e.nativeStack.2.1]
    exact e.timeSlot.1
  intro y reply
  have a := nativeMemory sp mem reply
  refine ⟨⟨reply.live,?_,transKeep h.keep (transKeep keep reply.keep),?_⟩,reply.resume.trans lr,?_⟩
  · rw [reply.stack,sp,link,BitVec.sub_add_cancel]
  · intro x hx
    exact (a x (fun p => p.elim (fun g => hx (.inl g)) False.elim)).trans (h.native x hx)
  · intro x hx
    exact a x (fun p => p.elim (fun g => hx (localPrivate g)) False.elim)

end Libp2p.ShellPollWindows.X86_64
