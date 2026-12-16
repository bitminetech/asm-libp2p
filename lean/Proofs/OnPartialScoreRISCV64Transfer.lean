import Proofs.OnPartialScoreRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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


def findPC (b : Address) := b-32016
def enterFind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 22 s) .nextPC (findPC base)) .x1
    (sequentialTarget base 22)) .PC (findPC base)

theorem transferFind (e : Boundary c p s) (l : Live c p s t 22) :
    Edge c 22 t (enterFind c.base t) ∧ Stable p s (enterFind c.base t) := by
  have prep : Stable p s (prepared c.base 22 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 22 t).regs.get? .PC = some (sitePC c.base 22) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 22 + (2065048#21).signExtend 64 = findPC c.base := by
    change c.base + 88#64 + (2065048#21).signExtend 64 = c.base-32016
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 22 + (2065048#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.findEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 22 t) (sitePC c.base 22) (sequentialTarget c.base 22)
    (2065048#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFind (b : Address) : sequentialTarget b 22 = b+92 := by
  change b + 88#64 + 4#64 = b + 92#64
  rw [BitVec.add_assoc]; rfl

theorem enterFind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFind b s).regs.get? r = s.regs.get? r := by
  rw [enterFind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def deliveryPC (b : Address) := b-10256
def enterDelivery (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 33 s) .nextPC (deliveryPC base)) .x1
    (sequentialTarget base 33)) .PC (deliveryPC base)

theorem transferDelivery (e : Boundary c p s) (l : Live c p s t 33) :
    Edge c 33 t (enterDelivery c.base t) ∧ Stable p s (enterDelivery c.base t) := by
  have prep : Stable p s (prepared c.base 33 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 33 t).regs.get? .PC = some (sitePC c.base 33) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 33 + (2086764#21).signExtend 64 = deliveryPC c.base := by
    change c.base + 132#64 + (2086764#21).signExtend 64 = c.base-10256
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 33 + (2086764#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.deliveryEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 33 t) (sitePC c.base 33) (sequentialTarget c.base 33)
    (2086764#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDelivery (b : Address) : sequentialTarget b 33 = b+136 := by
  change b + 132#64 + 4#64 = b + 136#64
  rw [BitVec.add_assoc]; rfl

theorem enterDelivery_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDelivery b s).regs.get? r = s.regs.get? r := by
  rw [enterDelivery,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def invalidPC (b : Address) := b+1440
def enterInvalid (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 35 s) .nextPC (invalidPC base)) .x1
    (sequentialTarget base 35)) .PC (invalidPC base)

theorem transferInvalid (e : Boundary c p s) (l : Live c p s t 35) :
    Edge c 35 t (enterInvalid c.base t) ∧ Stable p s (enterInvalid c.base t) := by
  have prep : Stable p s (prepared c.base 35 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 35 t).regs.get? .PC = some (sitePC c.base 35) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 35 + (1300#21).signExtend 64 = invalidPC c.base := by
    change c.base + 140#64 + (1300#21).signExtend 64 = c.base+1440
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 35 + (1300#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.invalidEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 35 t) (sitePC c.base 35) (sequentialTarget c.base 35)
    (1300#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkInvalid (b : Address) : sequentialTarget b 35 = b+144 := by
  change b + 140#64 + 4#64 = b + 144#64
  rw [BitVec.add_assoc]; rfl

theorem enterInvalid_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterInvalid b s).regs.get? r = s.regs.get? r := by
  rw [enterInvalid,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.OnPartialScore.RISCV64
