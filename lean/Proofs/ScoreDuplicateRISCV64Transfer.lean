import Proofs.ScoreDuplicateRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def deliveryPC (b : Address) := b-416
def enterDelivery (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 31 s) .nextPC (deliveryPC base)) .x1
    (sequentialTarget base 31)) .PC (deliveryPC base)

theorem transferDelivery (e : Boundary c p s) (l : Live c p s t 31) :
    Edge c 31 t (enterDelivery c.base t) ∧ Stable p s (enterDelivery c.base t) := by
  have prep : Stable p s (prepared c.base 31 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 31 t).regs.get? .PC = some (sitePC c.base 31) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 31 + (2096612#21).signExtend 64 = deliveryPC c.base := by
    change c.base + 124#64 + (2096612#21).signExtend 64 = c.base-416
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 31 + (2096612#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.deliveryEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 31 t) (sitePC c.base 31) (sequentialTarget c.base 31)
    (2096612#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDelivery (b : Address) : sequentialTarget b 31 = b+128 := by
  change b + 124#64 + 4#64 = b + 128#64
  rw [BitVec.add_assoc]; rfl

theorem enterDelivery_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDelivery b s).regs.get? r = s.regs.get? r := by
  rw [enterDelivery,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def invalidPC (b : Address) := b+11280
def enterInvalid (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 38 s) .nextPC (invalidPC base)) .x1
    (sequentialTarget base 38)) .PC (invalidPC base)

theorem transferInvalid (e : Boundary c p s) (l : Live c p s t 38) :
    Edge c 38 t (enterInvalid c.base t) ∧ Stable p s (enterInvalid c.base t) := by
  have prep : Stable p s (prepared c.base 38 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 38 t).regs.get? .PC = some (sitePC c.base 38) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 38 + (11128#21).signExtend 64 = invalidPC c.base := by
    change c.base + 152#64 + (11128#21).signExtend 64 = c.base+11280
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 38 + (11128#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.invalidEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 38 t) (sitePC c.base 38) (sequentialTarget c.base 38)
    (11128#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkInvalid (b : Address) : sequentialTarget b 38 = b+156 := by
  change b + 152#64 + 4#64 = b + 156#64
  rw [BitVec.add_assoc]; rfl

theorem enterInvalid_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterInvalid b s).regs.get? r = s.regs.get? r := by
  rw [enterInvalid,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.ScoreDuplicate.RISCV64
