import Proofs.OnClosedRISCV64Recorded
import Proofs.OnClosedRISCV64Flow
noncomputable section
namespace Libp2p.OnClosed.RISCV64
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

def searchPC (b : Address) := b-18368
def enterSearch (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 6 s) .nextPC (searchPC base)) .x1
    (sequentialTarget base 6)) .PC (searchPC base)

theorem transferSearch (e : Boundary c p s) (l : Live c p s t 6) :
    Edge c 6 t (enterSearch c.base t) ∧ Stable p s (enterSearch c.base t) := by
  have prep : Stable p s (prepared c.base 6 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 6 t).regs.get? .PC = some (sitePC c.base 6) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 6 + (2078760#21).signExtend 64 = searchPC c.base := by
    change c.base + 24#64 + (2078760#21).signExtend 64 = c.base -18368
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 6 + (2078760#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-18368) (by decide)
    unfold searchPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 6 t) (sitePC c.base 6) (sequentialTarget c.base 6)
    (2078760#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSearch (b : Address) : sequentialTarget b 6 = b+28 := by
  change b + 24#64 + 4#64 = b + 28#64
  rw [BitVec.add_assoc]; rfl

theorem enterSearch_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSearch b s).regs.get? r = s.regs.get? r := by
  rw [enterSearch,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def teardownPC (b : Address) := b+62992
def enterTeardown (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 23 s) .nextPC (teardownPC base)) .x1
    (sequentialTarget base 23)) .PC (teardownPC base)

theorem transferTeardown (e : Boundary c p s) (l : Live c p s t 23) :
    Edge c 23 t (enterTeardown c.base t) ∧ Stable p s (enterTeardown c.base t) := by
  have prep : Stable p s (prepared c.base 23 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 23 t).regs.get? .PC = some (sitePC c.base 23) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 23 + (62900#21).signExtend 64 = teardownPC c.base := by
    change c.base + 92#64 + (62900#21).signExtend 64 = c.base +62992
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 23 + (62900#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (62992) (by decide)
    unfold teardownPC; exact z
  have ex := execute_call (prepared c.base 23 t) (sitePC c.base 23) (sequentialTarget c.base 23)
    (62900#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkTeardown (b : Address) : sequentialTarget b 23 = b+96 := by
  change b + 92#64 + 4#64 = b + 96#64
  rw [BitVec.add_assoc]; rfl

theorem enterTeardown_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterTeardown b s).regs.get? r = s.regs.get? r := by
  rw [enterTeardown,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def releasePC (b : Address) := b-1728
def enterRelease (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 26 s) .nextPC (releasePC base)) .x1
    (sequentialTarget base 26)) .PC (releasePC base)

theorem transferRelease (e : Boundary c p s) (l : Live c p s t 26) :
    Edge c 26 t (enterRelease c.base t) ∧ Stable p s (enterRelease c.base t) := by
  have prep : Stable p s (prepared c.base 26 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 26 t).regs.get? .PC = some (sitePC c.base 26) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 26 + (2095320#21).signExtend 64 = releasePC c.base := by
    change c.base + 104#64 + (2095320#21).signExtend 64 = c.base -1728
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 26 + (2095320#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-1728) (by decide)
    unfold releasePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 26 t) (sitePC c.base 26) (sequentialTarget c.base 26)
    (2095320#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRelease (b : Address) : sequentialTarget b 26 = b+108 := by
  change b + 104#64 + 4#64 = b + 108#64
  rw [BitVec.add_assoc]; rfl

theorem enterRelease_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRelease b s).regs.get? r = s.regs.get? r := by
  rw [enterRelease,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.OnClosed.RISCV64
