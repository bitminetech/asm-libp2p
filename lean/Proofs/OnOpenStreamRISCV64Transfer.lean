import Proofs.OnOpenStreamRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


def lookupPC (b : Address) := b-73632
def enterLookup (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 9 s) .nextPC (lookupPC base)) .x1
    (sequentialTarget base 9)) .PC (lookupPC base)

theorem transferLookup (e : Boundary c p s) (l : Live c p s t 9) :
    Edge c 9 t (enterLookup c.base t) ∧ Stable p s (enterLookup c.base t) := by
  have prep : Stable p s (prepared c.base 9 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 9 t).regs.get? .PC = some (sitePC c.base 9) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 9 + (2023484#21).signExtend 64 = lookupPC c.base := by
    change c.base + 36#64 + (2023484#21).signExtend 64 = c.base-73632
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 9 + (2023484#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.lookupEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 9 t) (sitePC c.base 9) (sequentialTarget c.base 9)
    (2023484#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkLookup (b : Address) : sequentialTarget b 9 = b+40 := by
  change b + 36#64 + 4#64 = b + 40#64
  rw [BitVec.add_assoc]; rfl

theorem enterLookup_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLookup b s).regs.get? r = s.regs.get? r := by
  rw [enterLookup,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def allocatePC (b : Address) := b-528
def enterAllocate (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 35 s) .nextPC (allocatePC base)) .x1
    (sequentialTarget base 35)) .PC (allocatePC base)

theorem transferAllocate (e : Boundary c p s) (l : Live c p s t 35) :
    Edge c 35 t (enterAllocate c.base t) ∧ Stable p s (enterAllocate c.base t) := by
  have prep : Stable p s (prepared c.base 35 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 35 t).regs.get? .PC = some (sitePC c.base 35) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 35 + (2096484#21).signExtend 64 = allocatePC c.base := by
    change c.base + 140#64 + (2096484#21).signExtend 64 = c.base-528
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 35 + (2096484#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.allocateEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 35 t) (sitePC c.base 35) (sequentialTarget c.base 35)
    (2096484#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAllocate (b : Address) : sequentialTarget b 35 = b+144 := by
  change b + 140#64 + 4#64 = b + 144#64
  rw [BitVec.add_assoc]; rfl

theorem enterAllocate_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAllocate b s).regs.get? r = s.regs.get? r := by
  rw [enterAllocate,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def copyPC (b : Address) := b-75472
def enterCopy (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 50 s) .nextPC (copyPC base)) .x1
    (sequentialTarget base 50)) .PC (copyPC base)

theorem transferCopy (e : Boundary c p s) (l : Live c p s t 50) :
    Edge c 50 t (enterCopy c.base t) ∧ Stable p s (enterCopy c.base t) := by
  have prep : Stable p s (prepared c.base 50 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 50 t).regs.get? .PC = some (sitePC c.base 50) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 50 + (2021480#21).signExtend 64 = copyPC c.base := by
    change c.base + 200#64 + (2021480#21).signExtend 64 = c.base-75472
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 50 + (2021480#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.copyEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 50 t) (sitePC c.base 50) (sequentialTarget c.base 50)
    (2021480#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCopy (b : Address) : sequentialTarget b 50 = b+204 := by
  change b + 200#64 + 4#64 = b + 204#64
  rw [BitVec.add_assoc]; rfl

theorem enterCopy_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCopy b s).regs.get? r = s.regs.get? r := by
  rw [enterCopy,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def attemptPC (b : Address) := b+5424
def enterAttempt (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 65 s) .nextPC (attemptPC base)) .x1
    (sequentialTarget base 65)) .PC (attemptPC base)

theorem transferAttempt (e : Boundary c p s) (l : Live c p s t 65) :
    Edge c 65 t (enterAttempt c.base t) ∧ Stable p s (enterAttempt c.base t) := by
  have prep : Stable p s (prepared c.base 65 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 65 t).regs.get? .PC = some (sitePC c.base 65) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 65 + (5164#21).signExtend 64 = attemptPC c.base := by
    change c.base + 260#64 + (5164#21).signExtend 64 = c.base+5424
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 65 + (5164#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.attemptEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 65 t) (sitePC c.base 65) (sequentialTarget c.base 65)
    (5164#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAttempt (b : Address) : sequentialTarget b 65 = b+264 := by
  change b + 260#64 + 4#64 = b + 264#64
  rw [BitVec.add_assoc]; rfl

theorem enterAttempt_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAttempt b s).regs.get? r = s.regs.get? r := by
  rw [enterAttempt,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def notifyPC (b : Address) := b-74048
def enterNotify (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 74 s) .nextPC (notifyPC base)) .x1
    (sequentialTarget base 74)) .PC (notifyPC base)

theorem transferNotify (e : Boundary c p s) (l : Live c p s t 74) :
    Edge c 74 t (enterNotify c.base t) ∧ Stable p s (enterNotify c.base t) := by
  have prep : Stable p s (prepared c.base 74 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 74 t).regs.get? .PC = some (sitePC c.base 74) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 74 + (2022808#21).signExtend 64 = notifyPC c.base := by
    change c.base + 296#64 + (2022808#21).signExtend 64 = c.base-74048
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 74 + (2022808#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.notifyEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 74 t) (sitePC c.base 74) (sequentialTarget c.base 74)
    (2022808#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkNotify (b : Address) : sequentialTarget b 74 = b+300 := by
  change b + 296#64 + 4#64 = b + 300#64
  rw [BitVec.add_assoc]; rfl

theorem enterNotify_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterNotify b s).regs.get? r = s.regs.get? r := by
  rw [enterNotify,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.OnOpenStream.RISCV64
