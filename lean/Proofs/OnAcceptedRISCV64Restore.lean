import Proofs.OnAcceptedRISCV64Stack
noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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




theorem pop (e : Boundary c p s) (l47 : Live c p s t 69)
    (reg2at80 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 69 (some (c.frame,8)),event c.base 70,event c.base 71]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t70 := advanceRegister c.base 69 t .x1 c.caller
  obtain ⟨h47,l48⟩ := l47.load (j := 70) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at80))
    link write_x1 rfl (by decide) rfl
  have edge47 : Recorded c (event c.base 69 (some (c.frame,8))) t t70 := by
    apply h47.recorded
    change event c.base 69 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at80]; simp
  have reg2at81 : t70.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at80
  let t71 := advanceRegister c.base 70 t70 .x2 c.stack
  have effect48 := execute_stack_adjust (prepared c.base 70 t70) c.frame 80#12
    (by rw [prepare_read (by decide)]; exact reg2at81)
  have pop : c.frame + (80#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect48
  obtain ⟨h48,l49⟩ := l48.writeReg (j := 71) e .x2 c.stack rfl (by decide) rfl effect48
  have edge48 : Recorded c (event c.base 70) t70 t71 := h48.recorded rfl
  have reg1at82 : t71.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at82 : t71.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at82 : t71.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 71 t71) := l49.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 71 t71) c.caller (sequentialTarget c.base 71)
    (by rw [prepare_read (by decide)]; exact reg1at82) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2.1
  have edge49 : Recorded c (event c.base 71) t71 (returns c.base c.caller t71) :=
    Edge.recorded (l49.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t71).regs.get? r = t71.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t71,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at82,
    (kept .x1 (by decide) (by decide)).trans reg1at82,
    (kept .x10 (by decide) (by decide)).trans reg10at82,rfl⟩
  · exact edge47 (edge48 (edge49 (.done _)))

theorem restore (e : Boundary c p s) (l68 : Live c p s t 68)
    (sp : t.regs.get? .x2 = some c.frame) (d : Delta p c.rest (spills c p s) t) :
    ∃ u, SegmentAt c t (exitPath c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let m68 := t
  have ex68 := Observed.RISCV64.execute_addi (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 10) 0 _
    (show (rX_bits (.Regidx 0)).run (prepared c.base 68 m68) = .ok 0#64 _ from rfl) (put10 _ _)
  let m69 := advanceRegister c.base 68 m68 .x10 (0#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x10 (0#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have sp69 : m69.regs.get? .x2 = some c.frame := by
    rw [show m69 = advanceRegister c.base 68 m68 .x10 0#64 from rfl,
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact sp
  obtain ⟨u,seg,rest⟩ := pop e l69 sp69 (advance_known _ _ _ _ _ (by decide)) (keep0 e d)
  exact ⟨u,r68 seg,rest⟩

end Libp2p.OnAccepted.RISCV64
