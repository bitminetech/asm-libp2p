import Proofs.StreamProposeRISCV64Start
noncomputable section
namespace Libp2p.StreamPropose.RISCV64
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

open StreamQueue (Bytes Clear)

theorem selectFirst (e : Boundary c p s) (side : c.q.proposals = 0) (h : Initial c p s t) :
    ∃ z, Segment c.base c.caller t (selectTrace c) z ∧ Stable p s z ∧ SelectArgs c p s z := by
  let m8 := t
  obtain ⟨l8,sp,state,stream,list,mem⟩ := h
  rw [if_pos side] at l8
  have add8 := Observed.RISCV64.execute_addi (prepared c.base 8 m8) _
    (.Regidx 6) (.Regidx 11) (304) (c.stream) (reg6 _ _ ((prepare_read (by decide)).trans stream)) (put11 _ _)
  let m9 := advanceRegister c.base 8 m8 .x11 (c.selector.input)
  obtain ⟨h8,l9⟩ := l8.writeReg (j:=9) e .x11 (c.selector.input) rfl (by decide) rfl add8
  have r8 : Recorded c (event c.base 8) m8 m9 := h8.recorded rfl
  have a9 : m9.regs.get? .x10 = some c.state := by
    simp (disch := decide) only [m9,advance_other,store_other,advance_known,m8,state]
  have add9 := Observed.RISCV64.execute_addi (prepared c.base 9 m9) _
    (.Regidx 10) (.Regidx 10) (520) (c.state) (reg10 _ _ ((prepare_read (by decide)).trans a9)) (put10 _ _)
  let m10 := advanceRegister c.base 9 m9 .x10 (c.selector.config)
  obtain ⟨h9,l10⟩ := l9.writeReg (j:=10) e .x10 (c.selector.config) rfl (by decide) rfl add9
  have r9 : Recorded c (event c.base 9) m9 m10 := h9.recorded rfl
  have a10 : m10.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m10,m9,advance_other,store_other,advance_known,m8,sp]
  have add10 := Observed.RISCV64.execute_addi (prepared c.base 10 m10) _
    (.Regidx 2) (.Regidx 12) (40) (c.frame) (read_x2 _ _ ((prepare_read (by decide)).trans a10)) (put12 _ _)
  let m11 := advanceRegister c.base 10 m10 .x12 (c.selector.output)
  obtain ⟨h10,l11⟩ := l10.writeReg (j:=11) e .x12 (c.selector.output) rfl (by decide) rfl add10
  have r10 : Recorded c (event c.base 10) m10 m11 := h10.recorded rfl
  have next : sequentialTarget c.base 11 = c.selector.stop := by
    change c.base + 44#64 + 4#64 = c.base + 48#64
    rw [BitVec.add_assoc]; rfl
  have dest : sitePC c.base 11 + (660#21).signExtend 64 = c.selector.base := by
    change c.base + 44#64 + (660#64) = c.base + 704#64
    rw [BitVec.add_assoc]; rfl
  let final := jumped c.base 11 m11 c.selector.stop c.selector.base
  obtain ⟨h11,st,pc,lr⟩ := l11.call e (660) _ _ rfl next dest e.selectorEven
  have r11 : Recorded c (event c.base 11) m11 final := h11.recorded rfl
  refine ⟨final, r8 ( r9 ( r10 ( r11 ( .done _)))),st,pc,lr,?_,?_,?_,?_,mem⟩
  all_goals simp (disch := decide) only [final,m11,m10,m9,m8,advance_known,jumped_read,advance_other,sp]
end Libp2p.StreamPropose.RISCV64
