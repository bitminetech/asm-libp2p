import Proofs.GSSendMsgRISCV64Held
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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


theorem pop (e : Boundary c p s) (l80 : Live c p s t 80)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 80 (some (c.frame,8)),event c.base 81,event c.base 82]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t81 := advanceRegister c.base 80 t .x1 c.caller
  obtain ⟨h80,l81⟩ := l80.load (j := 81) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge80 : Recorded c (event c.base 80 (some (c.frame,8))) t t81 := by
    apply h80.recorded
    change event c.base 80 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at80]; simp
  have reg2at81 : t81.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t82 := advanceRegister c.base 81 t81 .x2 c.stack
  have effect81 := execute_stack_adjust (prepared c.base 81 t81) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect81
  obtain ⟨h81,l82⟩ := l81.writeReg (j := 82) e .x2 c.stack rfl (by decide) rfl effect81
  have edge81 : Recorded c (event c.base 81) t81 t82 := h81.recorded rfl
  have reg1at82 : t82.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t82.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t82.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 82 t82) := l82.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 82 t82) c.caller (sequentialTarget c.base 82)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge82 : Recorded c (event c.base 82) t82 (returns c.base c.caller t82) :=
    Edge.recorded (l82.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t82).regs.get? r = t82.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t82,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl⟩
  exact edge80 (edge81 (edge82 (.done _)))




theorem finish (e : Boundary c p s) (h : Ready c p s t 79 (result c p s))
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m79 := t
  obtain ⟨l79,sp,mem⟩ := h
  have add79 := Observed.RISCV64.execute_addi (prepared c.base 79 m79) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m80 := advanceRegister c.base 79 m79 .x10 (0)
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x10 (0) rfl (by decide) rfl add79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl

  have sp80 : m80.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z80 : m80.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu⟩ := pop e l80 sp80 z80 link
  exact ⟨u,r79 run,stable,pc,stack,ra,status,mu⟩

end Libp2p.GSSendMsg.RISCV64
