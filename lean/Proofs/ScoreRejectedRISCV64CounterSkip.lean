import Proofs.ScoreInvalidRISCV64Equal
import Proofs.ScoreRejectedRISCV64CounterDisabled
import Proofs.ScoreRejectedRISCV64CounterEmpty
import Proofs.ScoreRejectedRISCV64CounterAbsent
import Proofs.ScoreInvalidRISCV64Unique
import Proofs.ScoreInvalidRISCV64Branch
import Proofs.ObservedRISCV64
import Proofs.ScoreInvalidReference
import Proofs.KeepOutboundRISCV64CellOps
import Proofs.SlotRISCV64Steps
noncomputable section
namespace Libp2p.ScoreInvalid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem successRegisters (e : Boundary c p s) {m : Machine} (l : Live c p s t 13) (mem : t.mem = m.mem) (init : Initialized t) :
    ∃ u, Segment c.base c.caller t [event c.base 13,event c.base 14] u ∧ Final c p s u 0 m ∧ Initialized u := by
  let x := advanceRegister c.base 13 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 13 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=14) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 13) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 14 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 14 x) c.caller (sequentialTarget c.base 14)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 14) x (returns 14 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  have out : Initialized (returns 14 c.base c.caller x) := by
    simp only [returns,x,advanceRegister,prepared]
    repeat' apply Initialized.afterPut
    exact init
  refine ⟨_,edge (last (.done _)),⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩,out⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

theorem skipRegisters (e : Boundary c p s) (h : ¬active c.q) :
    ∃ v, Segment c.base c.caller s (visits c) v ∧ Final c p s v 0 s ∧ Initialized v := by
  by_cases he : enabled c.q
  case neg =>
    obtain ⟨_,first,l,m,g⟩ := disabledRegisters e he
    obtain ⟨_,exit,out⟩ := successRegisters e l m g
    exact ⟨_,by simpa [visits,route,he] using first.append exit,out⟩
  by_cases hu : occupied c.q
  case neg =>
    obtain ⟨_,first,l,m,g⟩ := emptyRegisters e he hu
    obtain ⟨_,exit,out⟩ := successRegisters e l m g
    exact ⟨_,by simpa [visits,route,he,hu] using first.append exit,out⟩
  have hf : ¬configured c.q := fun x => h ((outcome c.q).mpr ⟨he,hu,x⟩)
  obtain ⟨_,first,l,m,g⟩ := absentRegisters e he hu hf
  obtain ⟨_,exit,out⟩ := successRegisters e l m g
  exact ⟨_,by simpa [visits,route,he,hu,hf] using first.append exit,out⟩

end Libp2p.ScoreInvalid.RISCV64
