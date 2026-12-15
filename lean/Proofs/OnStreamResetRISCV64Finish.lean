import Proofs.OnStreamResetRISCV64Transfer
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem pop (e : Boundary c p s) (l14 : Live c p s t 29)
    (reg2at14 : t.regs.get? .x2 = some c.frame)
    (zero : t.regs.get? .x10 = some 0#64) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t ((resume c).drop 1) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t15 := advanceRegister c.base 29 t .x1 c.caller
  obtain ⟨h14,l15⟩ := l14.load (j := 30) (ptr := c.frame) (a := c.frame) (word := c.caller) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ⟨rfl,.inr (.inl (.inl rfl))⟩ (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact reg2at14))
    link write_x1 rfl (by decide) rfl
  have edge14 : Recorded c (event c.base 29 (some (c.frame,8))) t t15 := by
    apply h14.recorded
    change event c.base 29 ((t.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [reg2at14]; simp
  have reg2at15 : t15.regs.get? .x2 = some (c.frame) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact reg2at14
  let t16 := advanceRegister c.base 30 t15 .x2 c.stack
  have effect15 := execute_stack_adjust (prepared c.base 30 t15) c.frame 16#12
    (by rw [prepare_read (by decide)]; exact reg2at15)
  have pop : c.frame + (16#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  rw [pop] at effect15
  obtain ⟨h15,l16⟩ := l15.writeReg (j := 31) e .x2 c.stack rfl (by decide) rfl effect15
  have edge15 : Recorded c (event c.base 30) t15 t16 := h15.recorded rfl
  have reg1at16 : t16.regs.get? .x1 = some (c.caller) := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  have reg2at16 : t16.regs.get? .x2 = some (c.stack) := by
    exact advance_known _ _ _ _ _ (by decide)
  have reg10at16 : t16.regs.get? .x10 = some 0#64 :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ((advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans zero)
  have prep : Stable p s (prepared c.base 31 t16) := l16.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 31 t16) c.caller (sequentialTarget c.base 31)
    (by rw [prepare_read (by decide)]; exact reg1at16) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge16 : Recorded c (event c.base 31) t16 (returns c.base c.caller t16) :=
    Edge.recorded (l16.step e ret (read_put _ _ _)) rfl
  have kept (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
      (returns c.base c.caller t16).regs.get? r = t16.regs.get? r := by
    rw [returns,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,prepare_read next]
  refine ⟨returns c.base c.caller t16,?_,(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,
    (kept .x2 (by decide) (by decide)).trans reg2at16,
    (kept .x1 (by decide) (by decide)).trans reg1at16,
    (kept .x10 (by decide) (by decide)).trans reg10at16,rfl⟩
  exact edge14 (edge15 (edge16 (.done _)))



theorem finish (e : Boundary c p s) (l : Live c p s t 28)
    (sp : t.regs.get? .x2 = some c.frame) (link : loadWord p t c.frame = c.caller) :
    ∃ u, Segment c.base c.caller t (resume c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let w := advanceRegister c.base 28 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 28 t) _ (.Regidx 0) (.Regidx 10)
    0#12 0#64 (by rfl) (put10 _ _)
  obtain ⟨h,l'⟩ := l.writeReg (j:=29) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 28) t w := h.recorded rfl
  have stack : w.regs.get? .x2 = some c.frame :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  obtain ⟨u,last,st,pc,stack,ra,zero,m⟩ := pop e l' stack (advance_known _ _ _ _ _ (by decide)) link
  exact ⟨u,edge last,st,pc,stack,ra,zero,m⟩

end Libp2p.OnStreamReset.RISCV64
