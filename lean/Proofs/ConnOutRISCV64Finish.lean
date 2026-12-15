import Proofs.ConnOutRISCV64Loop

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem savedRA (e : Boundary c p s) (d : Delta p (edits c) (stage c p s) t) :
    mappedBytes (p.view t) c.frameBase 8 = c.caller := by
  have savedWord := (unchangedWord e d 0 (by decide) (by decide)).trans (readFrame e 0 (by decide))
  simp only [address,BitVec.add_zero] at savedWord
  refine savedWord.trans (Eq.trans ?_ (mapped_saved_word p s c.frameBase c.caller (e.contiguous _ (.inl rfl))))
  apply mapped_outside_word
  intro i hi j hj
  change p.physical _ ≠ address (p.physical (c.frameBase+16)) j
  rw [← e.contiguous _ (.inr (.inl rfl)) j hj]
  intro same
  have eq := e.injective _ _ (.inl (frameAt e i (by omega))) (.inl (frameWord e 16 (by decide) j hj)) same
  exact addrApart (p := c.frameBase) (i := i) (k := 16) (n := 8)
    (by decide) (by omega) (by omega) ⟨⟨j,hj⟩,eq⟩

theorem finish (e : Boundary c p s) (h : Copied c p s t (expected c p s)) :
    ∃ v, Segment c.base c.caller t (restore c) v ∧ Stable p s v ∧ v.regs.get? .PC = some c.caller ∧
      v.regs.get? .x2 = some c.stack ∧ v.regs.get? .x1 = some c.caller ∧
      v.regs.get? .x10 = some (status c.q) ∧ v.mem = t.mem := by
  let t25 := t
  have l25 := h.live
  have r25_2 := h.sp
  have r25_10 := h.code
  let t26 := advanceRegister c.base 25 t25 .x1 (c.caller)
  obtain ⟨h25,l26⟩ := l25.load (j := 26) (word := c.caller) (ptr := c.frameBase) (a := c.frameBase) e
    (.Regidx 2) (.Regidx 1) 0 .x1 (fun v => v) rfl (by simpa [address] using Call.readable.stack (c := c) 0 (Or.inl rfl))
    (frame_aligned (c := c) e.stackAligned) (BitVec.add_zero _) (read_x2 _ _ ((prepare_read (by decide)).trans r25_2))
    (savedRA e (h.diff.same h.mem)) write_x1 rfl (by decide) rfl
  have edge25 : Recorded c (event c.base 25 (some (c.frameBase,8))) t25 t26 := by
    apply h25.recorded
    change event c.base 25 ((t25.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [r25_2]; simp
  have r26_1 : t26.regs.get? .x1 = some (c.caller) := advance_known _ _ _ _ _ (by decide)
  have r26_2 : t26.regs.get? .x2 = some (c.frameBase) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r25_2
  have r26_10 : t26.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r25_10
  let t27 := advanceRegister c.base 26 t26 .x2 c.stack
  have effect26 := execute_stack_adjust (prepared c.base 26 t26) c.frameBase 176#12
    (by rw [prepare_read (by decide)]; exact r26_2)
  have pop : c.frameBase + (176#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect26
  obtain ⟨h26,l27⟩ := l26.writeReg (j := 27) e .x2 c.stack rfl (by decide) rfl effect26
  have edge26 : Recorded c (event c.base 26) t26 t27 := h26.recorded rfl
  have r27_1 : t27.regs.get? .x1 = some (c.caller) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r26_1
  have r27_10 : t27.regs.get? .x10 = some (status c.q) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r26_10
  have r27_2 : t27.regs.get? .x2 = some (c.stack) := advance_known _ _ _ _ _ (by decide)
  have prep : Stable p s (prepared c.base 27 t27) := l27.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 27 t27) c.caller (sequentialTarget c.base 27)
    (by rw [prepare_read (by decide)]; exact r27_1) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge27 : Recorded c (event c.base 27) t27 (returns c.base c.caller t27) :=
    Edge.recorded (l27.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t27).regs.get? r = t27.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t27,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans r27_2,
    (kept .x1 (by decide) (by decide)).trans r27_1,
    (kept .x10 (by decide) (by decide)).trans r27_10,rfl⟩
  exact edge25 (edge26 (edge27 (.done _)))

end Libp2p.ConnOut.RISCV64
