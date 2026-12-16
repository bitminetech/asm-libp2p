import Proofs.OnStreamWriteRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


def lookupPC (b : Address) := b-64
def enterLookup (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 7 s) .nextPC (lookupPC base)) .x1
    (sequentialTarget base 7)) .PC (lookupPC base)

theorem transferLookup (e : Boundary c p s) (l : Live c p s t 7) :
    Edge c 7 t (enterLookup c.base t) ∧ Stable p s (enterLookup c.base t) := by
  have prep : Stable p s (prepared c.base 7 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 7 t).regs.get? .PC = some (sitePC c.base 7) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 7 + (2097060#21).signExtend 64 = lookupPC c.base := by
    change c.base + 28#64 + (2097060#21).signExtend 64 = c.base-64
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 7 + (2097060#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.lookupEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 7 t) (sitePC c.base 7) (sequentialTarget c.base 7)
    (2097060#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkLookup (b : Address) : sequentialTarget b 7 = b+32 := by
  change b + 28#64 + 4#64 = b + 32#64
  rw [BitVec.add_assoc]; rfl

theorem enterLookup_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLookup b s).regs.get? r = s.regs.get? r := by
  rw [enterLookup,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def queuePC (b : Address) := b+50592
def enterQueue (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (queuePC base)) .x1
    (sequentialTarget base 27)) .PC (queuePC base)

theorem transferQueue (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterQueue c.base t) ∧ Stable p s (enterQueue c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (50484#21).signExtend 64 = queuePC c.base := by
    change c.base + 108#64 + (50484#21).signExtend 64 = c.base+50592
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (50484#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.queueEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (50484#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkQueue (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enterQueue_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterQueue b s).regs.get? r = s.regs.get? r := by
  rw [enterQueue,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def abortPC (b : Address) := b-1808
def enterAbort (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 34 s) .nextPC (abortPC base)) .x1
    (sequentialTarget base 34)) .PC (abortPC base)

theorem transferAbort (e : Boundary c p s) (l : Live c p s t 34) :
    Edge c 34 t (enterAbort c.base t) ∧ Stable p s (enterAbort c.base t) := by
  have prep : Stable p s (prepared c.base 34 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 34 t).regs.get? .PC = some (sitePC c.base 34) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 34 + (2095208#21).signExtend 64 = abortPC c.base := by
    change c.base + 136#64 + (2095208#21).signExtend 64 = c.base-1808
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 34 + (2095208#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.abortEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 34 t) (sitePC c.base 34) (sequentialTarget c.base 34)
    (2095208#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAbort (b : Address) : sequentialTarget b 34 = b+140 := by
  change b + 136#64 + 4#64 = b + 140#64
  rw [BitVec.add_assoc]; rfl

theorem enterAbort_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAbort b s).regs.get? r = s.regs.get? r := by
  rw [enterAbort,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next





end Libp2p.OnStreamWrite.RISCV64
