import Proofs.GSSendExtRISCV64Body
noncomputable section
namespace Libp2p.GSSendExt.RISCV64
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


theorem pop (e : Boundary c p s) (l28 : Live c p s t 28)
    (reg2at28 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 28 (some (c.frame,8)),event c.base 29,event c.base 30]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t29 := advanceRegister c.base 28 t .x1 c.caller
  obtain ⟨h28,l29⟩ := l28.load (j := 29) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at28))
    link write_x1 rfl (by decide) rfl
  have edge28 : Recorded c (event c.base 28 (some (c.frame,8))) t t29 := by
    apply h28.recorded
    change event c.base 28 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at28]; simp
  have reg2at29 : t29.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at28
  let t30 := advanceRegister c.base 29 t29 .x2 c.stack
  have effect29 := execute_stack_adjust (prepared c.base 29 t29) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at29)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect29
  obtain ⟨h29,l30⟩ := l29.writeReg (j := 30) e .x2 c.stack rfl (by decide) rfl effect29
  have edge29 : Recorded c (event c.base 29) t29 t30 := h29.recorded rfl
  have reg1at30 : t30.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at30 : t30.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at30 : t30.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 30 t30) := l30.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 30 t30) c.caller (sequentialTarget c.base 30)
    (by rw [prepare_read (by decide)]; exact reg1at30) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge30 : Recorded c (event c.base 30) t30 (returns c.base c.caller t30) :=
    Edge.recorded (l30.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t30).regs.get? r = t30.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t30,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at30,
    (kept .x1 (by decide) (by decide)).trans reg1at30,
    (kept .x10 (by decide) (by decide)).trans reg10at30,rfl⟩
  exact edge28 (edge29 (edge30 (.done _)))




theorem finish (e : Boundary c p s) (h : Ready c p s t 27 (result c p s))
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m27 := t
  obtain ⟨l27,sp,mem⟩ := h
  have add27 := Observed.RISCV64.execute_addi (prepared c.base 27 m27) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m28 := advanceRegister c.base 27 m27 .x10 (0)
  obtain ⟨h27,l28⟩ := l27.writeReg (j:=28) e .x10 (0) rfl (by decide) rfl add27
  have r27 : Recorded c (event c.base 27) m27 m28 := h27.recorded rfl

  have sp28 : m28.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z28 : m28.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu⟩ := pop e l28 sp28 z28 link
  exact ⟨u,r27 run,stable,pc,stack,ra,status,mu⟩

end Libp2p.GSSendExt.RISCV64
