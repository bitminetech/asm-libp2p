import Proofs.CtlPruneRISCV64View
import Proofs.CtlPruneRISCV64Flow
noncomputable section
namespace Libp2p.CtlPrune.RISCV64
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

def scanPC (b : Address) := b-38448
def enterScan (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 22 s) .nextPC (scanPC base)) .x1
    (sequentialTarget base 22)) .PC (scanPC base)

theorem transferScan (e : Boundary c p s) (l : Live c p s t 22) :
    Edge c 22 t (enterScan c.base t) ∧ Stable p s (enterScan c.base t) := by
  have prep : Stable p s (prepared c.base 22 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 22 t).regs.get? .PC = some (sitePC c.base 22) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 22 + (2058616#21).signExtend 64 = scanPC c.base := by
    change c.base + 88#64 + (2058616#21).signExtend 64 = c.base -38448
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 22 + (2058616#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-38448) (by decide)
    unfold scanPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 22 t) (sitePC c.base 22) (sequentialTarget c.base 22)
    (2058616#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkScan (b : Address) : sequentialTarget b 22 = b+92 := by
  change b + 88#64 + 4#64 = b + 92#64
  rw [BitVec.add_assoc]; rfl

theorem enterScan_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterScan b s).regs.get? r = s.regs.get? r := by
  rw [enterScan,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def removePC (b : Address) := b-53920
def enterRemove (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 90 s) .nextPC (removePC base)) .x1
    (sequentialTarget base 90)) .PC (removePC base)

theorem transferRemove (e : Boundary c p s) (l : Live c p s t 90) :
    Edge c 90 t (enterRemove c.base t) ∧ Stable p s (enterRemove c.base t) := by
  have prep : Stable p s (prepared c.base 90 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 90 t).regs.get? .PC = some (sitePC c.base 90) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 90 + (2042872#21).signExtend 64 = removePC c.base := by
    change c.base + 360#64 + (2042872#21).signExtend 64 = c.base -53920
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 90 + (2042872#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-53920) (by decide)
    unfold removePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 90 t) (sitePC c.base 90) (sequentialTarget c.base 90)
    (2042872#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRemove (b : Address) : sequentialTarget b 90 = b+364 := by
  change b + 360#64 + 4#64 = b + 364#64
  rw [BitVec.add_assoc]; rfl

theorem enterRemove_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRemove b s).regs.get? r = s.regs.get? r := by
  rw [enterRemove,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

end Libp2p.CtlPrune.RISCV64
