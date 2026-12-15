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



theorem checkTop1 (e : Boundary c p s) (l20 : Live c p s t 20)
    {k : Block} (h : Loop c k t) (fit : k.InHeap c.q)
    (cond : k.order = c.q.top) :
    ∃ u, Segment c.base c.caller t (top c) u ∧ Live c p s u 43 ∧
      Loop c k u ∧ u.regs.get? .x29 = some (freeTag k.order) ∧ u.mem = t.mem := by
  let t21 := advanceRegister c.base 20 t .x29 (freeTag k.order)
  have ex20 := Observed.RISCV64.execute_add (prepared c.base 20 t) _ (.Regidx 16) (.Regidx 11) (.Regidx 29) (flag) (word k.order)
    (reg11 _ _ ((prepare_read (by decide)).trans h.mask)) (reg16 _ _ ((prepare_read (by decide)).trans h.order)) (put29 _ _)
  obtain ⟨h20,l21⟩ := l20.writeReg (j := 21) e .x29 (freeTag k.order) rfl (by decide) rfl ex20
  have edge20 : Recorded c (event c.base 20) t t21 := h20.recorded rfl
  have r21_11 : t21.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.mask
  have r21_12 : t21.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.heap
  have r21_13 : t21.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.pos
  have r21_14 : t21.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.size
  have r21_15 : t21.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.cap
  have r21_16 : t21.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.order
  have r21_17 : t21.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.list
  have r21_29 : t21.regs.get? .x29 = some (freeTag k.order) := advance_known _ _ _ _ _ (by decide)
  have r21_30 : t21.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.nil
  have ex21 := branch21 e l21 r21_14 r21_15
  simp only [if_pos ((isTop e.valid fit).mpr cond)] at ex21
  let t43 := redirect c.base 21 43 t21
  obtain ⟨h21,l43⟩ := l21.taken (j := 43) e ex21
  have edge21 : Recorded c (event c.base 21) t21 t43 := h21.recorded rfl
  have r43_11 : t43.regs.get? .x11 = some (flag) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_11
  have r43_12 : t43.regs.get? .x12 = some (c.state+word c.q.start) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_12
  have r43_13 : t43.regs.get? .x13 = some (word k.pos) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_13
  have r43_14 : t43.regs.get? .x14 = some (word k.size) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_14
  have r43_15 : t43.regs.get? .x15 = some (word c.q.capacity) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_15
  have r43_16 : t43.regs.get? .x16 = some (word k.order) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_16
  have r43_17 : t43.regs.get? .x17 = some (c.state+word (head k.order)) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_17
  have r43_29 : t43.regs.get? .x29 = some (freeTag k.order) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_29
  have r43_30 : t43.regs.get? .x30 = some (nilLink) := (redirected _ _ _ _ _ (by decide) (by decide)).trans r21_30
  refine ⟨t43,?_,l43,?_⟩
  · exact edge20 (edge21 (.done _))
  exact ⟨⟨⟨r43_12,r43_14,r43_15,r43_16,r43_17,r43_11,r43_30⟩,r43_13⟩,r43_29,rfl⟩

end Libp2p.HeapFree.RISCV64
