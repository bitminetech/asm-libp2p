import Proofs.ChunkTakeRISCV64Frame

noncomputable section
namespace Libp2p.ChunkTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put13 put14 put15 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem finish (e : Boundary c p s) (l39 : Live c p s t 39)
    (reg2at39 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (afterCall c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t40 := advanceRegister c.base 39 t .x1 c.caller
  obtain ⟨h39,l40⟩ := l39.load (j := 40) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inr (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at39))
    link write_x1 rfl (by decide) rfl
  have edge39 : Recorded c (event c.base 39 (some (c.frame,8))) t t40 := by
    apply h39.recorded
    change event c.base 39 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at39]; simp
  have reg2at40 : t40.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at39
  let t41 := advanceRegister c.base 40 t40 .x2 c.stack
  have effect40 := execute_stack_adjust (prepared c.base 40 t40) c.frame 16#12
    (by rw [prepare_read (by decide)]; exact reg2at40)
  have pop : c.frame + (16#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect40
  obtain ⟨h40,l41⟩ := l40.writeReg (j := 41) e .x2 c.stack rfl (by decide) rfl effect40
  have edge40 : Recorded c (event c.base 40) t40 t41 := h40.recorded rfl
  have reg1at41 : t41.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at41 : t41.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at41 : t41.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 41 t41) := l41.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 41 t41) c.caller (sequentialTarget c.base 41)
    (by rw [prepare_read (by decide)]; exact reg1at41) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge41 : Recorded c (event c.base 41) t41 (returns c.base c.caller t41) :=
    Edge.recorded (l41.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t41).regs.get? r = t41.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t41,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at41,
    (kept .x1 (by decide) (by decide)).trans reg1at41,
    (kept .x10 (by decide) (by decide)).trans reg10at41,rfl⟩
  exact edge39 (edge40 (edge41 (.done _)))


end Libp2p.ChunkTake.RISCV64
