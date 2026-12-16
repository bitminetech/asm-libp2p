import Proofs.GSSendIdsRISCV64Held
noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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


theorem pop (e : Boundary c p s) (l55 : Live c p s t 55)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 55 (some (c.frame,8)),event c.base 56,event c.base 57]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t60 := advanceRegister c.base 55 t .x1 c.caller
  obtain ⟨h55,l56⟩ := l55.load (j := 56) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge55 : Recorded c (event c.base 55 (some (c.frame,8))) t t60 := by
    apply h55.recorded
    change event c.base 55 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at80]; simp
  have reg2at81 : t60.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t61 := advanceRegister c.base 56 t60 .x2 c.stack
  have effect56 := execute_stack_adjust (prepared c.base 56 t60) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect56
  obtain ⟨h56,l57⟩ := l56.writeReg (j := 57) e .x2 c.stack rfl (by decide) rfl effect56
  have edge56 : Recorded c (event c.base 56) t60 t61 := h56.recorded rfl
  have reg1at82 : t61.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t61.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t61.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 57 t61) := l57.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 57 t61) c.caller (sequentialTarget c.base 57)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge57 : Recorded c (event c.base 57) t61 (returns c.base c.caller t61) :=
    Edge.recorded (l57.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t61).regs.get? r = t61.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t61,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl⟩
  exact edge55 (edge56 (edge57 (.done _)))




theorem finish (e : Boundary c p s) (h : Ready c p s t 54 (result c p s))
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m54 := t
  obtain ⟨l54,sp,mem⟩ := h
  have add54 := Observed.RISCV64.execute_addi (prepared c.base 54 m54) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m55 := advanceRegister c.base 54 m54 .x10 (0)
  obtain ⟨h54,l55⟩ := l54.writeReg (j:=55) e .x10 (0) rfl (by decide) rfl add54
  have r54 : Recorded c (event c.base 54) m54 m55 := h54.recorded rfl

  have sp80 : m55.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z80 : m55.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu⟩ := pop e l55 sp80 z80 link
  exact ⟨u,r54 run,stable,pc,stack,ra,status,mu⟩

end Libp2p.GSSendIds.RISCV64
