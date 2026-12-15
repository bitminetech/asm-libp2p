import Proofs.PendFreeRISCV64Frame

noncomputable section
namespace Libp2p.PendFree.RISCV64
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


theorem finish (e : Boundary c p s) (l10 : Live c p s t 10)
    (reg2at10 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (afterCall c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t11 := advanceRegister c.base 10 t .x1 c.caller
  obtain ⟨h10,l11⟩ := l10.load (j := 11) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inr (.inl rfl)⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at10))
    link write_x1 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.frame,8))) t t11 := by
    apply h10.recorded
    change event c.base 10 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at10]; simp
  have reg2at11 : t11.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at10
  let t12 := advanceRegister c.base 11 t11 .x2 c.stack
  have effect11 := execute_stack_adjust (prepared c.base 11 t11) c.frame 16#12
    (by rw [prepare_read (by decide)]; exact reg2at11)
  have pop : c.frame + (16#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect11
  obtain ⟨h11,l12⟩ := l11.writeReg (j := 12) e .x2 c.stack rfl (by decide) rfl effect11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have reg1at12 : t12.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at12 : t12.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at12 : t12.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 12 t12) := l12.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 12 t12) c.caller (sequentialTarget c.base 12)
    (by rw [prepare_read (by decide)]; exact reg1at12) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge12 : Recorded c (event c.base 12) t12 (returns c.base c.caller t12) :=
    Edge.recorded (l12.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t12).regs.get? r = t12.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t12,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at12,
    (kept .x1 (by decide) (by decide)).trans reg1at12,
    (kept .x10 (by decide) (by decide)).trans reg10at12,rfl⟩
  exact edge10 (edge11 (edge12 (.done _)))


end Libp2p.PendFree.RISCV64
