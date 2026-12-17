import Proofs.SlotX86_64Steps
import Proofs.ShellPrepareX86_64Failure
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.ShellPrepare.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u v : Cpu} {first : Bool} {rc err : Code} {mode prior : ShellFcntl.Flags} {last : Option Code}


theorem stored {x y : Bool} (e : Boundary r b s) (ready : Ready r b u (fd s) (requestPtr s))
    (w : Waiting s u) (reply : Reply u v rc err x y last) :
    ∃ t, Single r b v (store b s) t ∧ Closing b s rc t := by
  have h : Saved s v.mem := by rw [reply.memory];exact w.saved
  have im := loaded e h.1
  have keep := retain w.kept reply.kept
  have pc := reply.resume.trans ready.resume
  have live := reply.live
  have result := reply.result
  have stack : v.regs.rsp = frame s := by rw [reply.stack,w.stack,link,BitVec.sub_add_cancel]
  have rp := (e.stack (frame s+8) (by simp)).1
  have op := e.outW
  have dst := h.2.2
  have mask : v.regs.rax &&& 4294967295#64 = rc.setWidth 64 :=
    (Slot.X86_64.trunc_double v.regs.rax).trans (congrArg (BitVec.setWidth 64) result)
  have clear : Value.trunc .d (rc.setWidth 64) = rc.setWidth 64 := by
    simp [Slot.X86_64.trunc_double,Slot.low32,BitVec.setWidth_setWidth_of_le]
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := keep
  simp [frame,output,BitVec.sub_eq_add_neg,BitVec.add_assoc] at pc stack rp op dst
  have all : ∃ t, Single r b v (store b s) t ∧ t.rip = b+114 ∧ t.ms = none ∧
      t.regs.rsp = frame s ∧ Retained s t ∧ t.mem = v.mem.writeSize .q (output s) (rc.setWidth 64) := by
    apply execute e (xs:=[26,27,28])
    simp [store,Retained,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,link,requestPtr,output,resume,child,ret,word,api,BitVec.sub_eq_add_neg,pc,live,im,stack,mask,clear,rp,op,dst,
      a0,a1,a2,a3,a4,a5,a6,a7,a8]
  obtain ⟨t,g,p,l,st,k',mem⟩ := all
  refine ⟨t,g,p,l,st,k',?_,?_⟩
  · rw [mem]
    exact h.next e ((show Stable (transient s) v.mem v.mem from fun _ _ => rfl).word (fun _ hit => .inr hit))
  · rw [mem];exact readStored _ _ _

end Libp2p.ShellPrepare.X86_64
