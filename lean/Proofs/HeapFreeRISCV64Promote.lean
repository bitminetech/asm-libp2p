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



theorem checkPromote (e : Boundary c p s) (l39 : Live c p s t 39)
    {k : Block} (h : Fixed c k t) (pos : t.regs.get? .x13 = some (word k.parent.pos)) :
    ∃ u, Segment c.base c.caller t (promote c) u ∧ Live c p s u 20 ∧
      Loop c k.parent u ∧ u.mem = t.mem := by
  let t40 := advanceRegister c.base 39 t .x14 (word k.parent.size)
  have ex39 := Observed.RISCV64.execute_add (prepared c.base 39 t) _ (.Regidx 14) (.Regidx 14) (.Regidx 14) (word k.size) (word k.size)
    (reg14 _ _ ((prepare_read (by decide)).trans h.size)) (reg14 _ _ ((prepare_read (by decide)).trans h.size)) (put14 _ _)
  have val39 : (word k.size) + (word k.size) = word k.parent.size := parentWidth k
  rw [val39] at ex39
  obtain ⟨h39,l40⟩ := l39.writeReg (j := 40) e .x14 (word k.parent.size) rfl (by decide) rfl ex39
  have edge39 : Recorded c (event c.base 39) t t40 := h39.recorded rfl
  have r40_11 : t40.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.mask
  have r40_12 : t40.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.heap
  have r40_13 : t40.regs.get? .x13 = some (word k.parent.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans pos
  have r40_14 : t40.regs.get? .x14 = some (word k.parent.size) := advance_known _ _ _ _ _ (by decide)
  have r40_15 : t40.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.cap
  have r40_16 : t40.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.order
  have r40_17 : t40.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.list
  have r40_30 : t40.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.nil
  let t41 := advanceRegister c.base 40 t40 .x16 (word k.parent.order)
  have ex40 := Observed.RISCV64.execute_addi (prepared c.base 40 t40) _ (.Regidx 16) (.Regidx 16) (1#12) (word k.order)
    (reg16 _ _ ((prepare_read (by decide)).trans r40_16)) (put16 _ _)
  have val40 : (word k.order) + sign_extend (m := 64) (1#12) = word k.parent.order := (BitVec.ofNat_add ..).symm
  rw [val40] at ex40
  obtain ⟨h40,l41⟩ := l40.writeReg (j := 41) e .x16 (word k.parent.order) rfl (by decide) rfl ex40
  have edge40 : Recorded c (event c.base 40) t40 t41 := h40.recorded rfl
  have r41_11 : t41.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_11
  have r41_12 : t41.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_12
  have r41_13 : t41.regs.get? .x13 = some (word k.parent.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_13
  have r41_14 : t41.regs.get? .x14 = some (word k.parent.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_14
  have r41_15 : t41.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_15
  have r41_16 : t41.regs.get? .x16 = some (word k.parent.order) := advance_known _ _ _ _ _ (by decide)
  have r41_17 : t41.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_17
  have r41_30 : t41.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r40_30
  let t42 := advanceRegister c.base 41 t41 .x17 (c.state+word (head k.parent.order))
  have ex41 := Observed.RISCV64.execute_addi (prepared c.base 41 t41) _ (.Regidx 17) (.Regidx 17) (8#12) (c.state+word (head k.order))
    (reg17 _ _ ((prepare_read (by decide)).trans r41_17)) (put17 _ _)
  have val41 : (c.state+word (head k.order)) + sign_extend (m := 64) (8#12) = c.state+word (head k.parent.order) := by rw [BitVec.add_assoc]; exact congrArg (c.state + ·) (parentHead k)
  rw [val41] at ex41
  obtain ⟨h41,l42⟩ := l41.writeReg (j := 42) e .x17 (c.state+word (head k.parent.order)) rfl (by decide) rfl ex41
  have edge41 : Recorded c (event c.base 41) t41 t42 := h41.recorded rfl
  have r42_11 : t42.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_11
  have r42_12 : t42.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_12
  have r42_13 : t42.regs.get? .x13 = some (word k.parent.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_13
  have r42_14 : t42.regs.get? .x14 = some (word k.parent.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_14
  have r42_15 : t42.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_15
  have r42_16 : t42.regs.get? .x16 = some (word k.parent.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_16
  have r42_17 : t42.regs.get? .x17 = some (c.state+word (head k.parent.order)) := advance_known _ _ _ _ _ (by decide)
  have r42_30 : t42.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r41_30
  have ex42 := branch42 e l42
  let t20 := redirect c.base 42 20 t42
  obtain ⟨h42,l20⟩ := l42.taken (j := 20) e ex42
  have edge42 : Recorded c (event c.base 42) t42 t20 := h42.recorded rfl
  have r20_11 : t20.regs.get? .x11 = some (flag) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_11
  have r20_12 : t20.regs.get? .x12 = some (c.state+word c.q.start) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_12
  have r20_13 : t20.regs.get? .x13 = some (word k.parent.pos) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_13
  have r20_14 : t20.regs.get? .x14 = some (word k.parent.size) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_14
  have r20_15 : t20.regs.get? .x15 = some (word c.q.capacity) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_15
  have r20_16 : t20.regs.get? .x16 = some (word k.parent.order) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_16
  have r20_17 : t20.regs.get? .x17 = some (c.state+word (head k.parent.order)) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_17
  have r20_30 : t20.regs.get? .x30 = some (nilLink) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r42_30
  refine ⟨t20,?_,l20,?_⟩
  · exact edge39 (edge40 (edge41 (edge42 (.done _))))
  exact ⟨⟨⟨r20_12,r20_14,r20_15,r20_16,r20_17,r20_11,r20_30⟩,r20_13⟩,rfl⟩

end Libp2p.HeapFree.RISCV64
