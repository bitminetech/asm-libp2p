import Proofs.SeenAddRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.SeenAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg14 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put14 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def allocPC (b : Address) := b+36048
def enterAlloc (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 14 s) .nextPC (allocPC base)) .x1
    (sequentialTarget base 14)) .PC (allocPC base)

theorem transferAlloc (e : Boundary c p s) (l : Live c p s t 14) :
    Edge c 14 t (enterAlloc c.base t) ∧ Stable p s (enterAlloc c.base t) := by
  have prep : Stable p s (prepared c.base 14 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 14 t).regs.get? .PC = some (sitePC c.base 14) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 14 + (35992#21).signExtend 64 = allocPC c.base := by
    change c.base + 56#64 + (35992#21).signExtend 64 = c.base+36048
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 14 + (35992#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.allocEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 14 t) (sitePC c.base 14) (sequentialTarget c.base 14)
    (35992#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAlloc (b : Address) : sequentialTarget b 14 = b+60 := by
  change b + 56#64 + 4#64 = b + 60#64
  rw [BitVec.add_assoc]; rfl

theorem enterAlloc_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAlloc b s).regs.get? r = s.regs.get? r := by
  rw [enterAlloc,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def freePC (b : Address) := b-608
def enterFree (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 20 s) .nextPC (freePC base)) .x1
    (sequentialTarget base 20)) .PC (freePC base)

theorem transferFree (e : Boundary c p s) (l : Live c p s t 20) :
    Edge c 20 t (enterFree c.base t) ∧ Stable p s (enterFree c.base t) := by
  have prep : Stable p s (prepared c.base 20 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 20 t).regs.get? .PC = some (sitePC c.base 20) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 20 + (2096464#21).signExtend 64 = freePC c.base := by
    change c.base + 80#64 + (2096464#21).signExtend 64 = c.base-608
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 20 + (2096464#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.freeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 20 t) (sitePC c.base 20) (sequentialTarget c.base 20)
    (2096464#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFree (b : Address) : sequentialTarget b 20 = b+84 := by
  change b + 80#64 + 4#64 = b + 84#64
  rw [BitVec.add_assoc]; rfl

theorem enterFree_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFree b s).regs.get? r = s.regs.get? r := by
  rw [enterFree,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next





end Libp2p.SeenAdd.RISCV64
