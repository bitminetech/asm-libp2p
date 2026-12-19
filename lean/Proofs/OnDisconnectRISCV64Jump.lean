import Proofs.OnDisconnectRISCV64Recorded
import Proofs.OnDisconnectRISCV64Flow
noncomputable section
namespace Libp2p.OnDisconnect.RISCV64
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

def searchPC (b : Address) := b-16768
def enterSearch (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 7 s) .nextPC (searchPC base)) .x1
    (sequentialTarget base 7)) .PC (searchPC base)

theorem transferSearch (e : Boundary c p s) (l : Live c p s t 7) :
    Edge c 7 t (enterSearch c.base t) ∧ Stable p s (enterSearch c.base t) := by
  have prep : Stable p s (prepared c.base 7 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 7 t).regs.get? .PC = some (sitePC c.base 7) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 7 + (2080356#21).signExtend 64 = searchPC c.base := by
    change c.base + 28#64 + (2080356#21).signExtend 64 = c.base -16768
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 7 + (2080356#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-16768) (by decide)
    unfold searchPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 7 t) (sitePC c.base 7) (sequentialTarget c.base 7)
    (2080356#21) current (read_put _ _ _) even (e.profile _ prep).1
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

def otherPC (b : Address) := b+4112
def enterOther (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 28 s) .nextPC (otherPC base)) .x1
    (sequentialTarget base 28)) .PC (otherPC base)

theorem transferOther (e : Boundary c p s) (l : Live c p s t 28) :
    Edge c 28 t (enterOther c.base t) ∧ Stable p s (enterOther c.base t) := by
  have prep : Stable p s (prepared c.base 28 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 28 t).regs.get? .PC = some (sitePC c.base 28) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 28 + (4000#21).signExtend 64 = otherPC c.base := by
    change c.base + 112#64 + (4000#21).signExtend 64 = c.base +4112
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 28 + (4000#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (4112) (by decide)
    unfold otherPC; exact z
  have ex := execute_call (prepared c.base 28 t) (sitePC c.base 28) (sequentialTarget c.base 28)
    (4000#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkOther (b : Address) : sequentialTarget b 28 = b+116 := by
  change b + 112#64 + 4#64 = b + 116#64
  rw [BitVec.add_assoc]; rfl

theorem enterOther_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterOther b s).regs.get? r = s.regs.get? r := by
  rw [enterOther,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def closePC (b : Address) := b+352
def enterClose (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 37 s) .nextPC (closePC base)) .x1
    (sequentialTarget base 37)) .PC (closePC base)

theorem transferClose (e : Boundary c p s) (l : Live c p s t 37) :
    Edge c 37 t (enterClose c.base t) ∧ Stable p s (enterClose c.base t) := by
  have prep : Stable p s (prepared c.base 37 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 37 t).regs.get? .PC = some (sitePC c.base 37) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 37 + (204#21).signExtend 64 = closePC c.base := by
    change c.base + 148#64 + (204#21).signExtend 64 = c.base +352
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 37 + (204#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (352) (by decide)
    unfold closePC; exact z
  have ex := execute_call (prepared c.base 37 t) (sitePC c.base 37) (sequentialTarget c.base 37)
    (204#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkClose (b : Address) : sequentialTarget b 37 = b+152 := by
  change b + 148#64 + 4#64 = b + 152#64
  rw [BitVec.add_assoc]; rfl

theorem enterClose_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterClose b s).regs.get? r = s.regs.get? r := by
  rw [enterClose,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.OnDisconnect.RISCV64
