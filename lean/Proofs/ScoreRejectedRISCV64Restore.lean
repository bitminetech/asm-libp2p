import Proofs.ScoreRejectedRISCV64Start
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem pop (e : Boundary c p s) (l23 : Live c p s t 23)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 23 (some (c.frame,8)),event c.base 24,event c.base 25]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem ∧ controls u = controls t := by
  let t60 := advanceRegister c.base 23 t .x1 c.caller
  obtain ⟨h23,l24⟩ := l23.load (j := 24) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl (.inl ⟨rfl,.inl (.inl rfl)⟩) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge23 : Recorded c (event c.base 23 (some (c.frame,8))) t t60 := by
    apply h23.recorded
    change event c.base 23 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at80]; simp
  have reg2at81 : t60.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t61 := advanceRegister c.base 24 t60 .x2 c.stack
  have effect24 := execute_stack_adjust (prepared c.base 24 t60) c.frame 64#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (64#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect24
  obtain ⟨h24,l25⟩ := l24.writeReg (j := 25) e .x2 c.stack rfl (by decide) rfl effect24
  have edge24 : Recorded c (event c.base 24) t60 t61 := h24.recorded rfl
  have reg1at82 : t61.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t61.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t61.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 25 t61) := l25.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 25 t61) c.caller (sequentialTarget c.base 25)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge25 : Recorded c (event c.base 25) t61 (returns c.base c.caller t61) :=
    Edge.recorded (l25.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t61).regs.get? r = t61.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t61,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl,?_⟩
  · exact edge23 (edge24 (edge25 (.done _)))
  simp (disch := decide) only [controls,kept,t61,t60,advance_other]




theorem restore {m : Machine} (e : Boundary c p s) (h : Ready c p s t 22 m)
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (epilogue c).tail u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m22 := t
  obtain ⟨l22,sp,mem⟩ := h
  have add22 := Observed.RISCV64.execute_addi (prepared c.base 22 m22) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m23 := advanceRegister c.base 22 m22 .x10 (0)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x10 (0) rfl (by decide) rfl add22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl

  have sp80 : m23.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z80 : m23.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu,fc⟩ := pop e l23 sp80 z80 link
  exact ⟨u,r22 run,stable,pc,stack,ra,status,mu,fc.trans (by simp (disch := decide) only [controls,m23,m22,advance_other])⟩


end Libp2p.ScoreRejected.RISCV64
