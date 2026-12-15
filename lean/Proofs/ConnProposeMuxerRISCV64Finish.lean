import Proofs.ConnProposeMuxerRISCV64Ready
noncomputable section
namespace Libp2p.ConnProposeMuxer.RISCV64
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


theorem success (e : Boundary c p s) {m : Machine} (l : Live c p s t 28) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 28,event c.base 29] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 28 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 28 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=29) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 28) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 29 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 29 x) c.caller (sequentialTarget c.base 29)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 29) x (returns 29 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

theorem failure (e : Boundary c p s) {m : Machine} (l : Live c p s t 26) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 26,event c.base 27] u ∧ Final c p s u 1 m := by
  let x := advanceRegister c.base 26 t .x10 1#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 26 t) _ (.Regidx 0) (.Regidx 10) 1 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=27) e .x10 1#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 26) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 27 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 27 x) c.caller (sequentialTarget c.base 27)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 27) x (returns 27 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

end Libp2p.ConnProposeMuxer.RISCV64
