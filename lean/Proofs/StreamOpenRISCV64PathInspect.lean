import Proofs.StreamOpenRISCV64Literal
import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)

variable {m n : Machine}


theorem stepInspect (e : Boundary c p s)  (l25 : Live c p s t 25) (mem : t.mem = (allocated c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame)) :
    ∃ u, Segment c.base c.caller t (inspectPath c) u ∧ Live c p s u (if slot c.q = 0#64 then 101 else 27) ∧
      u.mem = (allocated c p s).mem ∧ u.regs.get? .x2 = some (c.frame) ∧ u.regs.get? .x13 = some (slot c.q) := by
  let m25 := t
  have ptr25 : m25.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  have ok25 : c.readable (c.frame+72) 8 := ⟨rfl,.inl (.inl ⟨72,by decide,by decide,rfl⟩ : c.writable (c.frame+72))⟩
  have read25 : loadWord p m25 (c.frame+72) = slot c.q := by
    rw [sameRead p (show m25.mem = (allocated c p s).mem from mem)]; exact slotRead e
  let m26 := advanceRegister c.base 25 m25 .x13 (slot c.q)
  obtain ⟨h25,l26⟩ := l25.load (j:=26) (ptr:=c.frame) (a:=c.frame+72) (word:=slot c.q) e
    (.Regidx 2) (.Regidx 13) 72 .x13 id rfl ok25 (alignRead e ok25) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr25))
    read25 put13 rfl (by decide) rfl
  have r25 : Recorded c (event c.base 25 (some (c.frame+72,8))) m25 m26 := by
    apply h25.recorded
    change event c.base 25 ((m25.regs.get? .x2).map (fun y => (y + (72#64),8))) = _
    rw [ptr25]; rfl
  have bl : m26.regs.get? .x13 = some (slot c.q) := by
    simp (disch := decide) only [m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  let m27 := go c.base 26 101 m26 (slot c.q = 0#64)
  obtain ⟨h26,l27⟩ := l26.choose (j:=101) (k:=27) e rfl (slot c.q = 0#64) (branch26 e l26 bl)
  have r26 : Recorded c (event c.base 26) m26 m27 := h26.recorded rfl
  refine ⟨m27,r25 (r26 (.done _)),l27,(go_mem _ _ _ _ _).trans mem,?_,?_⟩
  · simp (disch := decide) only [m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m27,m26,m25,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterAlloc_other,enterGreet_other,enterOffer_other,enterDispose_other,enterDrop_other,k2,BitVec.add_zero] <;> rfl

end Libp2p.StreamOpen.RISCV64
