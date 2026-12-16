import Proofs.PruneToRISCV64Delta
noncomputable section
namespace Libp2p.PruneTo.RISCV64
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


theorem pop (e : Boundary c p s) (l40 : Live c p s t 40)
    (reg2at40 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 40 (some (c.frame,8)),event c.base 41,event c.base 42]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t41 := advanceRegister c.base 40 t .x1 c.caller
  obtain ⟨h40,l41⟩ := l40.load (j := 41) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl (.inl rfl)⟩ (e.aligned _ (.inl ⟨rfl,.inl (.inl rfl)⟩)) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at40))
    link write_x1 rfl (by decide) rfl
  have edge40 : Recorded c (event c.base 40 (some (c.frame,8))) t t41 := by
    apply h40.recorded
    change event c.base 40 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at40]; simp
  have reg2at41 : t41.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at40
  let t42 := advanceRegister c.base 41 t41 .x2 c.stack
  have effect41 := execute_stack_adjust (prepared c.base 41 t41) c.frame 112#12
    (by rw [prepare_read (by decide)]; exact reg2at41)
  have pop : c.frame + (112#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect41
  obtain ⟨h41,l42⟩ := l41.writeReg (j := 42) e .x2 c.stack rfl (by decide) rfl effect41
  have edge41 : Recorded c (event c.base 41) t41 t42 := h41.recorded rfl
  have reg1at42 : t42.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at42 : t42.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at42 : t42.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 42 t42) := l42.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 42 t42) c.caller (sequentialTarget c.base 42)
    (by rw [prepare_read (by decide)]; exact reg1at42) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge42 : Recorded c (event c.base 42) t42 (returns c.base c.caller t42) :=
    Edge.recorded (l42.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t42).regs.get? r = t42.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t42,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at42,
    (kept .x1 (by decide) (by decide)).trans reg1at42,
    (kept .x10 (by decide) (by decide)).trans reg10at42,rfl⟩
  exact edge40 (edge41 (edge42 (.done _)))





end Libp2p.PruneTo.RISCV64
