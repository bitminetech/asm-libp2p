import Proofs.MeshAddRISCV64Delta
noncomputable section
namespace Libp2p.MeshAdd.RISCV64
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


theorem pop (e : Boundary c p s) (l32 : Live c p s t 32)
    (reg2at32 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ([event c.base 32 (some (c.frame,8)),event c.base 33,event c.base 34]) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t33 := advanceRegister c.base 32 t .x1 c.caller
  obtain ⟨h32,l33⟩ := l32.load (j := 33) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inl rfl⟩ (e.aligned _ (.inl ⟨rfl,.inl rfl⟩)) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at32))
    link write_x1 rfl (by decide) rfl
  have edge32 : Recorded c (event c.base 32 (some (c.frame,8))) t t33 := by
    apply h32.recorded
    change event c.base 32 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at32]; simp
  have reg2at33 : t33.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at32
  let t34 := advanceRegister c.base 33 t33 .x2 c.stack
  have effect33 := execute_stack_adjust (prepared c.base 33 t33) c.frame 16#12
    (by rw [prepare_read (by decide)]; exact reg2at33)
  have pop : c.frame + (16#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect33
  obtain ⟨h33,l34⟩ := l33.writeReg (j := 34) e .x2 c.stack rfl (by decide) rfl effect33
  have edge33 : Recorded c (event c.base 33) t33 t34 := h33.recorded rfl
  have reg1at34 : t34.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at34 : t34.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at34 : t34.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 34 t34) := l34.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 34 t34) c.caller (sequentialTarget c.base 34)
    (by rw [prepare_read (by decide)]; exact reg1at34) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge34 : Recorded c (event c.base 34) t34 (returns c.base c.caller t34) :=
    Edge.recorded (l34.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t34).regs.get? r = t34.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t34,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at34,
    (kept .x1 (by decide) (by decide)).trans reg1at34,
    (kept .x10 (by decide) (by decide)).trans reg10at34,rfl⟩
  exact edge32 (edge33 (edge34 (.done _)))





end Libp2p.MeshAdd.RISCV64
