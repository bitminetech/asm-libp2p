import Proofs.GSSendSubRISCV64Held
noncomputable section
namespace Libp2p.GSSendSub.RISCV64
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


theorem pop (e : Boundary c p s) (l88 : Live c p s t 88)
    (reg2at88 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 88 (some (c.frame,8)),event c.base 89,event c.base 90]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t89 := advanceRegister c.base 88 t .x1 c.caller
  obtain ⟨h88,l89⟩ := l88.load (j := 89) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at88))
    link write_x1 rfl (by decide) rfl
  have edge88 : Recorded c (event c.base 88 (some (c.frame,8))) t t89 := by
    apply h88.recorded
    change event c.base 88 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at88]; simp
  have reg2at89 : t89.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at88
  let t90 := advanceRegister c.base 89 t89 .x2 c.stack
  have effect89 := execute_stack_adjust (prepared c.base 89 t89) c.frame 32#12
    (by rw [prepare_read (by decide)]; exact reg2at89)
  have pop : c.frame + (32#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect89
  obtain ⟨h89,l90⟩ := l89.writeReg (j := 90) e .x2 c.stack rfl (by decide) rfl effect89
  have edge89 : Recorded c (event c.base 89) t89 t90 := h89.recorded rfl
  have reg1at90 : t90.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at90 : t90.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at90 : t90.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 90 t90) := l90.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 90 t90) c.caller (sequentialTarget c.base 90)
    (by rw [prepare_read (by decide)]; exact reg1at90) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge90 : Recorded c (event c.base 90) t90 (returns c.base c.caller t90) :=
    Edge.recorded (l90.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t90).regs.get? r = t90.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t90,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at90,
    (kept .x1 (by decide) (by decide)).trans reg1at90,
    (kept .x10 (by decide) (by decide)).trans reg10at90,rfl⟩
  exact edge88 (edge89 (edge90 (.done _)))




theorem finish (e : Boundary c p s) (h : Ready c p s t 87 (result c p s))
    (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (exitPhase c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m87 := t
  obtain ⟨l87,sp,mem⟩ := h
  have add87 := Observed.RISCV64.execute_addi (prepared c.base 87 m87) _
    (.Regidx 0) (.Regidx 10) (0) (0) rfl (put10 _ _)
  let m88 := advanceRegister c.base 87 m87 .x10 (0)
  obtain ⟨h87,l88⟩ := l87.writeReg (j:=88) e .x10 (0) rfl (by decide) rfl add87
  have r87 : Recorded c (event c.base 87) m87 m88 := h87.recorded rfl

  have sp88 : m88.regs.get? .x2 = some c.frame := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  have z88 : m88.regs.get? .x10 = some 0#64 := advance_known _ _ _ _ _ (by decide)
  obtain ⟨u,run,stable,pc,stack,ra,status,mu⟩ := pop e l88 sp88 z88 link
  exact ⟨u,r87 run,stable,pc,stack,ra,status,mu⟩

end Libp2p.GSSendSub.RISCV64
