import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem checkChoose0 (e : Boundary c p s) (l37 : Live c p s t 37)
    {k : Block} (h : Loop c k t) (fit : k.InHeap c.q) (hdr : Header c.q k.buddy)
    (bd : t.regs.get? .x5 = some (word k.buddy))
    (cond : ¬ k.pos ≤ k.buddy) :
    ∃ u, Segment c.base c.caller t (choose c k) u ∧ Live c p s u 39 ∧
      Fixed c k u ∧ u.regs.get? .x13 = some (word k.parent.pos) ∧ u.mem = t.mem := by
  have cap := capacity e.valid
  unfold Header at hdr
  have lim := fit.2.2.2.1
  have bp := exactWord (show k.buddy < 2^64 by omega)
  have pp := exactWord (show k.pos < 2^64 by omega)
  have cmp : ¬ (word k.pos).toNat ≤ (word k.buddy).toNat := by rwa [pp,bp]
  have low : k.parent.pos = k.buddy := Nat.min_eq_right (by omega)
  have ex37 := branch37 e l37 bd h.pos
  simp only [if_neg (cmp)] at ex37
  let t38 := proceed c.base 37 t
  obtain ⟨h37,l38⟩ := l37.fall (j := 38) e rfl ex37
  have edge37 : Recorded c (event c.base 37) t t38 := h37.recorded rfl
  have r38_5 : t38.regs.get? .x5 = some (word k.buddy) := (proceeded _ _ _ _ (by decide) (by decide)).trans bd
  have r38_11 : t38.regs.get? .x11 = some (flag) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.mask
  have r38_12 : t38.regs.get? .x12 = some (c.state+word c.q.start) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.heap
  have r38_14 : t38.regs.get? .x14 = some (word k.size) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.size
  have r38_15 : t38.regs.get? .x15 = some (word c.q.capacity) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.cap
  have r38_16 : t38.regs.get? .x16 = some (word k.order) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.order
  have r38_17 : t38.regs.get? .x17 = some (c.state+word (head k.order)) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.list
  have r38_30 : t38.regs.get? .x30 = some (nilLink) := (proceeded _ _ _ _ (by decide) (by decide)).trans h.nil
  let t39 := advanceRegister c.base 38 t38 .x13 (word k.buddy)
  have ex38 := Observed.RISCV64.execute_addi (prepared c.base 38 t38) _ (.Regidx 5) (.Regidx 13) (0#12) (word k.buddy)
    (reg5 _ _ ((prepare_read (by decide)).trans r38_5)) (put13 _ _)
  have val38 : (word k.buddy) + sign_extend (m := 64) (0#12) = word k.buddy := BitVec.add_zero _
  rw [val38] at ex38
  obtain ⟨h38,l39⟩ := l38.writeReg (j := 39) e .x13 (word k.buddy) rfl (by decide) rfl ex38
  have edge38 : Recorded c (event c.base 38) t38 t39 := h38.recorded rfl
  have r39_11 : t39.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_11
  have r39_12 : t39.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_12
  have r39_13 : t39.regs.get? .x13 = some (word k.buddy) := advance_known _ _ _ _ _ (by decide)
  have r39_14 : t39.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_14
  have r39_15 : t39.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_15
  have r39_16 : t39.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_16
  have r39_17 : t39.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_17
  have r39_30 : t39.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r38_30
  refine ⟨t39,?_,l39,?_⟩
  · rw [choose,if_neg cond]
    exact edge37 (edge38 (.done _))
  rw [low]
  exact ⟨⟨r39_12,r39_14,r39_15,r39_16,r39_17,r39_11,r39_30⟩,r39_13,rfl⟩

end Libp2p.HeapFree.RISCV64
