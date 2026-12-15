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



theorem checkProbe0 (e : Boundary c p s) (l22 : Live c p s t 22)
    {k : Block} (h : Loop c k t) (tagged : t.regs.get? .x29 = some (freeTag k.order))
    (hd : Header c.q k.buddy) (read : loadWord p t (c.state+word (c.q.start+k.buddy)) = c.q.tag k.buddy)
    (cond : c.q.tag k.buddy = freeTag k.order) :
    ∃ u, Segment c.base c.caller t (probe c k) u ∧ Live c p s u 26 ∧
      Loop c k u ∧ u.regs.get? .x29 = some (freeTag k.order) ∧
        u.regs.get? .x5 = some (word k.buddy) ∧ u.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) ∧ u.mem = t.mem := by
  have slot := slotTag e.valid hd
  let t23 := advanceRegister c.base 22 t .x5 (word k.buddy)
  have ex22 := execute_xor (prepared c.base 22 t) _ (.Regidx 14) (.Regidx 13) (.Regidx 5) (word k.pos) (word k.size)
    (reg13 _ _ ((prepare_read (by decide)).trans h.pos)) (reg14 _ _ ((prepare_read (by decide)).trans h.size)) (put5 _ _)
  have val22 : (word k.pos) ^^^ (word k.size) = word k.buddy := (BitVec.ofNat_xor).symm
  rw [val22] at ex22
  obtain ⟨h22,l23⟩ := l22.writeReg (j := 23) e .x5 (word k.buddy) rfl (by decide) rfl ex22
  have edge22 : Recorded c (event c.base 22) t t23 := h22.recorded rfl
  have r23_5 : t23.regs.get? .x5 = some (word k.buddy) := advance_known _ _ _ _ _ (by decide)
  have r23_11 : t23.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.mask
  have r23_12 : t23.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.heap
  have r23_13 : t23.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.pos
  have r23_14 : t23.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.size
  have r23_15 : t23.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.cap
  have r23_16 : t23.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.order
  have r23_17 : t23.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.list
  have r23_29 : t23.regs.get? .x29 = some (freeTag k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans tagged
  have r23_30 : t23.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.nil
  let t24 := advanceRegister c.base 23 t23 .x6 (c.state+word (c.q.start+k.buddy))
  have ex23 := Observed.RISCV64.execute_add (prepared c.base 23 t23) _ (.Regidx 5) (.Regidx 12) (.Regidx 6) (c.state+word c.q.start) (word k.buddy)
    (reg12 _ _ ((prepare_read (by decide)).trans r23_12)) (reg5 _ _ ((prepare_read (by decide)).trans r23_5)) (put6 _ _)
  have val23 : (c.state+word c.q.start) + (word k.buddy) = c.state+word (c.q.start+k.buddy) := plus _ _ _
  rw [val23] at ex23
  obtain ⟨h23,l24⟩ := l23.writeReg (j := 24) e .x6 (c.state+word (c.q.start+k.buddy)) rfl (by decide) rfl ex23
  have edge23 : Recorded c (event c.base 23) t23 t24 := h23.recorded rfl
  have r24_5 : t24.regs.get? .x5 = some (word k.buddy) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_5
  have r24_6 : t24.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) := advance_known _ _ _ _ _ (by decide)
  have r24_11 : t24.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_11
  have r24_12 : t24.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_12
  have r24_13 : t24.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_13
  have r24_14 : t24.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_14
  have r24_15 : t24.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_15
  have r24_16 : t24.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_16
  have r24_17 : t24.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_17
  have r24_29 : t24.regs.get? .x29 = some (freeTag k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_29
  have r24_30 : t24.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r23_30
  have addr24 : (c.state+word (c.q.start+k.buddy)) + sign_extend (m := 64) (0#12) = c.state+word (c.q.start+k.buddy) := (BitVec.add_zero _)
  let t25 := advanceRegister c.base 24 t24 .x7 (c.q.tag k.buddy)
  obtain ⟨h24,l25⟩ := l24.load (j := 25) (word := c.q.tag k.buddy) (ptr := c.state+word (c.q.start+k.buddy)) (a := c.state+word (c.q.start+k.buddy)) e
    (.Regidx 6) (.Regidx 7) 0 .x7 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, slot,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned slot.1) addr24 (reg6 _ _ ((prepare_read (by decide)).trans r24_6))
    (read) put7 rfl (by decide) rfl
  have edge24 : Recorded c (event c.base 24 (some (c.state+word (c.q.start+k.buddy),8))) t24 t25 := by
    apply h24.recorded
    change event c.base 24 ((t24.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r24_6]
    simp only [Option.map_some,addr24]
  have r25_5 : t25.regs.get? .x5 = some (word k.buddy) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_5
  have r25_6 : t25.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_6
  have r25_7 : t25.regs.get? .x7 = some (c.q.tag k.buddy) := advance_known _ _ _ _ _ (by decide)
  have r25_11 : t25.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_11
  have r25_12 : t25.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_12
  have r25_13 : t25.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_13
  have r25_14 : t25.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_14
  have r25_15 : t25.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_15
  have r25_16 : t25.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_16
  have r25_17 : t25.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_17
  have r25_29 : t25.regs.get? .x29 = some (freeTag k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_29
  have r25_30 : t25.regs.get? .x30 = some (nilLink) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r24_30
  have ex25 := branch25 e l25 r25_7 r25_29
  simp only [if_neg (show ¬(c.q.tag k.buddy ≠ freeTag k.order) from fun ne => ne cond)] at ex25
  let t26 := proceed c.base 25 t25
  obtain ⟨h25,l26⟩ := l25.fall (j := 26) e rfl ex25
  have edge25 : Recorded c (event c.base 25) t25 t26 := h25.recorded rfl
  have r26_5 : t26.regs.get? .x5 = some (word k.buddy) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_5
  have r26_6 : t26.regs.get? .x6 = some (c.state+word (c.q.start+k.buddy)) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_6
  have r26_11 : t26.regs.get? .x11 = some (flag) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_11
  have r26_12 : t26.regs.get? .x12 = some (c.state+word c.q.start) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_12
  have r26_13 : t26.regs.get? .x13 = some (word k.pos) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_13
  have r26_14 : t26.regs.get? .x14 = some (word k.size) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_14
  have r26_15 : t26.regs.get? .x15 = some (word c.q.capacity) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_15
  have r26_16 : t26.regs.get? .x16 = some (word k.order) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_16
  have r26_17 : t26.regs.get? .x17 = some (c.state+word (head k.order)) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_17
  have r26_29 : t26.regs.get? .x29 = some (freeTag k.order) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_29
  have r26_30 : t26.regs.get? .x30 = some (nilLink) := (proceeded _ _ _ _ (by decide) (by decide)).trans r25_30
  refine ⟨t26,?_,l26,?_⟩
  · exact edge22 (edge23 (edge24 (edge25 (.done _))))
  exact ⟨⟨⟨r26_12,r26_14,r26_15,r26_16,r26_17,r26_11,r26_30⟩,r26_13⟩,r26_29,r26_5,r26_6,rfl⟩

end Libp2p.HeapFree.RISCV64
