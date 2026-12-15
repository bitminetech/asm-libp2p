import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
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



theorem checkBegin0 (e : Boundary c p s) (l0 : Live c p s t 0)
    (input : t.regs.get? .x11 = some c.input) (base : t.regs.get? .x10 = some c.state)
    (load : loadWord p t c.input = c.q.offset) (cond : c.q.offset ≠ 0#64) :
    ∃ u, Segment c.base c.caller t (beginFree c) u ∧ Live c p s u 2 ∧
      u.mem = t.mem ∧ u.regs.get? .x10 = some c.state ∧ u.regs.get? .x13 = some c.q.offset := by
  have addr0 : (c.input) + sign_extend (m := 64) (0#12) = c.input := (BitVec.add_zero _)
  let t1 := advanceRegister c.base 0 t .x13 (c.q.offset)
  obtain ⟨h0,l1⟩ := l0.load (j := 1) (word := c.q.offset) (ptr := c.input) (a := c.input) e
    (.Regidx 11) (.Regidx 13) 0 .x13 (fun w => w) rfl ⟨rfl,Or.inl rfl⟩
    e.inputAligned addr0 (reg11 _ _ ((prepare_read (by decide)).trans input))
    (load) put13 rfl (by decide) rfl
  have edge0 : Recorded c (event c.base 0 (some (c.input,8))) t t1 := by
    apply h0.recorded
    change event c.base 0 ((t.regs.get? .x11).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [input]
    simp only [Option.map_some,addr0]
  have r1_10 : t1.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans base
  have r1_13 : t1.regs.get? .x13 = some (c.q.offset) := advance_known _ _ _ _ _ (by decide)
  have ex1 := branch1 e l1 r1_13
  simp only [if_neg (cond)] at ex1
  let t2 := proceed c.base 1 t1
  obtain ⟨h1,l2⟩ := l1.fall (j := 2) e rfl ex1
  have edge1 : Recorded c (event c.base 1) t1 t2 := h1.recorded rfl
  have r2_10 : t2.regs.get? .x10 = some (c.state) := (proceeded _ _ _ _ (by decide) (by decide)).trans r1_10
  have r2_13 : t2.regs.get? .x13 = some (c.q.offset) := (proceeded _ _ _ _ (by decide) (by decide)).trans r1_13
  refine ⟨t2,?_,l2,?_⟩
  · exact edge0 (edge1 (.done _))
  exact ⟨rfl,r2_10,r2_13⟩

end Libp2p.HeapFree.RISCV64
