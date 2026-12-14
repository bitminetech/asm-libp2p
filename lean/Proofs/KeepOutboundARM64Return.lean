import Proofs.KeepOutboundARM64Loop
import Proofs.KeepOutboundARM64Restore

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

def finishEvents (c : Context) : List Access := plain c 58 :: restoreEvents c.base c.stack

theorem finishSafe (c : Context) : Safe c (finishEvents c) := by
  intro ev he
  simp only [finishEvents,restoreEvents,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try exact .none
  · exact .stack (off:=80) (by decide)
  · exact .stack (off:=64) (by decide)
  · exact .stack (off:=48) (by decide)
  · exact .stack (off:=32) (by decide)
  · exact .stack (off:=16) (by decide)
  · simp only;rw [← BitVec.add_zero c.stack];exact .stack (off:=0) (by decide)

structure Returned (c : Context) (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  sp : t.sp = s.sp
  live : t.status = s.status
  result : t.readReg64 .x0 = 0
  data : Data c s (adjust c.input) t.mem
  platform : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  regs : ∀ i < 10, t.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (19+i)))
  fp : t.readReg64 .x29 = s.readReg64 .x29
  link : t.readReg64 .lr = s.readReg64 .lr

theorem finish (e : Entry c s) (done : Done c s (adjust c.input) t) :
    ∃ u, Steps c (finishEvents c) t u ∧ Returned c s u := by
  obtain ⟨h,pc⟩ := done
  let v := (t.writeReg64 .x0 0).setPC (atSite c.base 59)
  obtain ⟨step,_,zero,_⟩ := clearStatus h.data.frame.image h.running pc
  have sp : v.sp = c.stack := h.sp
  have al : v.spAligned = true := (MplexHeader.ARM64.sp_alignment v).mpr (sp.symm ▸ e.frameAligned)
  have can : ∀ i < 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8*i)) 8 = true := by
    intro i hi
    rw [sp]
    exact h.data.frame.readable _ _ (e.stackRead i (by omega))
  have saved := h.data.saved
  have pair : v.mem.read64 v.sp = s.readReg64 .x29 ∧ v.mem.read64 (v.sp + 8) = s.readReg64 .lr := by
    rw [sp]
    exact ⟨by simpa [Context.stackAt,stackWord] using saved 0 (by decide),saved 1 (by decide)⟩
  have rest : ∀ i < 10, v.mem.read64 (v.sp + BitVec.ofNat 64 (8*(i+2))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19+i))) := by
    intro i hi
    rw [sp]
    have eq := saved (i+2) (by omega)
    rw [stackWord,if_neg (by omega),if_neg (by omega),show 17+(i+2)=19+i by omega] at eq
    exact eq
  obtain ⟨u,r,ret,mem,live,stack,result,regs,fp,lr,plat⟩ :=
    restoreFrame (s:=v) h.data.frame.image h.running rfl al (sp.trans e.stack.symm) can pair rest
  rw [sp] at r
  exact ⟨u,⟨Retires.append step r.retire,finishSafe c⟩,ret,stack,(live.trans h.running).trans e.running.symm,
    result.trans zero,by rw [mem];exact h.data,plat.trans h.platform,regs,fp,lr⟩

theorem serial (c : Context) :
    ∃ tr : List Access, tr.length ≤ 64 * (c.input.peers.length + prefixSize c.input) + 55 ∧
      ∀ s, Entry c s → ∃ t, Steps c tr s t ∧ Returned c s t := by
  obtain ⟨a,len,run⟩ := throughLoop c
  refine ⟨a++finishEvents c,?_,?_⟩
  · rw [List.length_append,show (finishEvents c).length = 8 from rfl];omega
  · intro s e
    obtain ⟨t,r,done⟩ := run s e
    obtain ⟨u,r',post⟩ := finish e done
    exact ⟨u,r.join r',post⟩

end Libp2p.KeepOutbound.ARM64
