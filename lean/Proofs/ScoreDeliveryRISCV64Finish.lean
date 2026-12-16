import Proofs.ScoreDeliveryRISCV64Unique
import Proofs.ScoreDeliveryRISCV64Branch
import Proofs.ObservedRISCV64
import Proofs.ScoreDeliveryReference
import Proofs.KeepOutboundRISCV64CellOps
import Proofs.SlotRISCV64Steps
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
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

def returnsAt (i : Fin 80) (base caller : Address) (s : Machine) : Machine :=
  put (put (prepared base i s) .nextPC caller) .PC caller

def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem ∧
  t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ controls t = controls s

theorem success (e : Boundary c p s) {m : Machine} (l : Live c p s t 13) (mem : t.mem = m.mem)
    (stack : t.regs.get? .x2 = some c.stack) (ra : t.regs.get? .x1 = some c.caller)
    (fc : controls t = controls s) :
    ∃ u, Segment c.base c.caller t [event c.base 13,event c.base 14] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 13 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 13 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=14) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 13) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans ra
  have prep : Stable p s (prepared c.base 14 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 14 x) c.caller (sequentialTarget c.base 14)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 14) x (returnsAt 14 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem,?_,?_,?_⟩
  · rw [returnsAt,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
    exact advance_known _ _ _ _ _ (by decide)
  · simpa (disch := decide) only [returnsAt,x,read_put_other,prepare_read,advance_other] using stack
  · simpa (disch := decide) only [returnsAt,x,read_put_other,prepare_read,advance_other] using ra
  · simpa (disch := decide) only [controls,returnsAt,x,read_put_other,prepare_read,advance_other] using fc

end Libp2p.ScoreDelivery.RISCV64
