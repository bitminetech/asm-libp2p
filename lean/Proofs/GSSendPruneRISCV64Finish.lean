import Proofs.GSSendPruneRISCV64Held
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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


theorem pop (e : Boundary c p s) (l87 : Live c p s t 87)
    (reg2at87 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 87 (some (c.frame,8)),event c.base 88,event c.base 89]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t88 := advanceRegister c.base 87 t .x1 c.caller
  obtain ⟨h87,l88⟩ := l87.load (j := 88) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at87))
    link write_x1 rfl (by decide) rfl
  have edge87 : Recorded c (event c.base 87 (some (c.frame,8))) t t88 := by
    apply h87.recorded
    change event c.base 87 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at87]; simp
  have reg2at88 : t88.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at87
  let t89 := advanceRegister c.base 88 t88 .x2 c.stack
  have effect88 := execute_stack_adjust (prepared c.base 88 t88) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at88)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect88
  obtain ⟨h88,l89⟩ := l88.writeReg (j := 89) e .x2 c.stack rfl (by decide) rfl effect88
  have edge88 : Recorded c (event c.base 88) t88 t89 := h88.recorded rfl
  have reg1at89 : t89.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at89 : t89.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at89 : t89.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 89 t89) := l89.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 89 t89) c.caller (sequentialTarget c.base 89)
    (by rw [prepare_read (by decide)]; exact reg1at89) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge89 : Recorded c (event c.base 89) t89 (returns c.base c.caller t89) :=
    Edge.recorded (l89.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t89).regs.get? r = t89.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t89,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at89,
    (kept .x1 (by decide) (by decide)).trans reg1at89,
    (kept .x10 (by decide) (by decide)).trans reg10at89,rfl⟩
  exact edge87 (edge88 (edge89 (.done _)))




theorem finish (e : Boundary c p s) (h : Ready c p s t 86 (result c p s))
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m86 := t
  obtain ⟨l86,sp,mem⟩ := h
  have add86 := Observed.RISCV64.execute_addi (prepared c.base 86 m86) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m87 := advanceRegister c.base 86 m86 .x10 (0)
  obtain ⟨h86,l87⟩ := l86.writeReg (j:=87) e .x10 (0) rfl (by decide) rfl add86
  have r86 : Recorded c (event c.base 86) m86 m87 := h86.recorded rfl

  have sp87 : m87.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z87 : m87.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu⟩ := pop e l87 sp87 z87 link
  exact ⟨u,r86 run,stable,pc,stack,ra,status,mu⟩

end Libp2p.GSSendPrune.RISCV64
