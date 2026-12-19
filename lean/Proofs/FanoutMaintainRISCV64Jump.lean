import Proofs.FanoutMaintainRISCV64Begin
import Proofs.FanoutMaintainRISCV64Flow
noncomputable section
namespace Libp2p.FanoutMaintain.RISCV64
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

def collectPC (b : Address) := b-5504
def enterCollect (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 66 s) .nextPC (collectPC base)) .x1
    (sequentialTarget base 66)) .PC (collectPC base)

theorem transferCollect (e : Boundary c p s) (l : Live c p s t 66) :
    Edge c 66 t (enterCollect c.base t) ∧ Stable p s (enterCollect c.base t) := by
  have prep : Stable p s (prepared c.base 66 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 66 t).regs.get? .PC = some (sitePC c.base 66) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 66 + (2091384#21).signExtend 64 = collectPC c.base := by
    change c.base + 264#64 + (2091384#21).signExtend 64 = c.base -5504
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 66 + (2091384#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-5504) (by decide)
    unfold collectPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 66 t) (sitePC c.base 66) (sequentialTarget c.base 66)
    (2091384#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCollect (b : Address) : sequentialTarget b 66 = b+268 := by
  change b + 264#64 + 4#64 = b + 268#64
  rw [BitVec.add_assoc]; rfl

theorem enterCollect_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCollect b s).regs.get? r = s.regs.get? r := by
  rw [enterCollect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def permutePC (b : Address) := b-51216
def enterPermute (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 74 s) .nextPC (permutePC base)) .x1
    (sequentialTarget base 74)) .PC (permutePC base)

theorem transferPermute (e : Boundary c p s) (l : Live c p s t 74) :
    Edge c 74 t (enterPermute c.base t) ∧ Stable p s (enterPermute c.base t) := by
  have prep : Stable p s (prepared c.base 74 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 74 t).regs.get? .PC = some (sitePC c.base 74) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 74 + (2045640#21).signExtend 64 = permutePC c.base := by
    change c.base + 296#64 + (2045640#21).signExtend 64 = c.base -51216
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 74 + (2045640#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-51216) (by decide)
    unfold permutePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 74 t) (sitePC c.base 74) (sequentialTarget c.base 74)
    (2045640#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkPermute (b : Address) : sequentialTarget b 74 = b+300 := by
  change b + 296#64 + 4#64 = b + 300#64
  rw [BitVec.add_assoc]; rfl

theorem enterPermute_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterPermute b s).regs.get? r = s.regs.get? r := by
  rw [enterPermute,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def reportPC (b : Address) := b-5504
def enterReport (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (reportPC base)) .x1
    (sequentialTarget base 27)) .PC (reportPC base)

theorem transferReport (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterReport c.base t) ∧ Stable p s (enterReport c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (2091540#21).signExtend 64 = reportPC c.base := by
    change c.base + 108#64 + (2091540#21).signExtend 64 = c.base -5504
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (2091540#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-5504) (by decide)
    unfold reportPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (2091540#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReport (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enterReport_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReport b s).regs.get? r = s.regs.get? r := by
  rw [enterReport,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.FanoutMaintain.RISCV64
