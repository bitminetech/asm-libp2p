import Proofs.QDialFailedRISCV64Recorded
import Proofs.QDialFailedRISCV64Flow
noncomputable section
namespace Libp2p.QDialFailed.RISCV64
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

def searchPC (b : Address) := b-59520
def enterSearch (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 7 s) .nextPC (searchPC base)) .x1
    (sequentialTarget base 7)) .PC (searchPC base)

theorem transferSearch (e : Boundary c p s) (l : Live c p s t 7) :
    Edge c 7 t (enterSearch c.base t) ∧ Stable p s (enterSearch c.base t) := by
  have prep : Stable p s (prepared c.base 7 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 7 t).regs.get? .PC = some (sitePC c.base 7) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 7 + (2037604#21).signExtend 64 = searchPC c.base := by
    change c.base + 28#64 + (2037604#21).signExtend 64 = c.base -59520
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 7 + (2037604#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-59520) (by decide)
    unfold searchPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 7 t) (sitePC c.base 7) (sequentialTarget c.base 7)
    (2037604#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSearch (b : Address) : sequentialTarget b 7 = b+32 := by
  change b + 28#64 + 4#64 = b + 32#64
  rw [BitVec.add_assoc]; rfl

theorem enterSearch_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSearch b s).regs.get? r = s.regs.get? r := by
  rw [enterSearch,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def reasonPC (b : Address) := b-944
def enterReason (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 22 s) .nextPC (reasonPC base)) .x1
    (sequentialTarget base 22)) .PC (reasonPC base)

theorem transferReason (e : Boundary c p s) (l : Live c p s t 22) :
    Edge c 22 t (enterReason c.base t) ∧ Stable p s (enterReason c.base t) := by
  have prep : Stable p s (prepared c.base 22 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 22 t).regs.get? .PC = some (sitePC c.base 22) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 22 + (2096120#21).signExtend 64 = reasonPC c.base := by
    change c.base + 88#64 + (2096120#21).signExtend 64 = c.base -944
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 22 + (2096120#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-944) (by decide)
    unfold reasonPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 22 t) (sitePC c.base 22) (sequentialTarget c.base 22)
    (2096120#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReason (b : Address) : sequentialTarget b 22 = b+92 := by
  change b + 88#64 + 4#64 = b + 92#64
  rw [BitVec.add_assoc]; rfl

theorem enterReason_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReason b s).regs.get? r = s.regs.get? r := by
  rw [enterReason,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def teardownPC (b : Address) := b+21840
def enterTeardown (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (teardownPC base)) .x1
    (sequentialTarget base 27)) .PC (teardownPC base)

theorem transferTeardown (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterTeardown c.base t) ∧ Stable p s (enterTeardown c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (21732#21).signExtend 64 = teardownPC c.base := by
    change c.base + 108#64 + (21732#21).signExtend 64 = c.base +21840
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (21732#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (21840) (by decide)
    unfold teardownPC; exact z
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (21732#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkTeardown (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enterTeardown_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterTeardown b s).regs.get? r = s.regs.get? r := by
  rw [enterTeardown,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def releasePC (b : Address) := b-42880
def enterRelease (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 30 s) .nextPC (releasePC base)) .x1
    (sequentialTarget base 30)) .PC (releasePC base)

theorem transferRelease (e : Boundary c p s) (l : Live c p s t 30) :
    Edge c 30 t (enterRelease c.base t) ∧ Stable p s (enterRelease c.base t) := by
  have prep : Stable p s (prepared c.base 30 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 30 t).regs.get? .PC = some (sitePC c.base 30) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 30 + (2054152#21).signExtend 64 = releasePC c.base := by
    change c.base + 120#64 + (2054152#21).signExtend 64 = c.base -42880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 30 + (2054152#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-42880) (by decide)
    unfold releasePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 30 t) (sitePC c.base 30) (sequentialTarget c.base 30)
    (2054152#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRelease (b : Address) : sequentialTarget b 30 = b+124 := by
  change b + 120#64 + 4#64 = b + 124#64
  rw [BitVec.add_assoc]; rfl

theorem enterRelease_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRelease b s).regs.get? r = s.regs.get? r := by
  rw [enterRelease,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.QDialFailed.RISCV64
