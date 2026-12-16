import Proofs.YamuxStreamRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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


def firstPC (b : Address) := b-848
def enterFirst (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 15 s) .nextPC (firstPC base)) .x1
    (sequentialTarget base 15)) .PC (firstPC base)

theorem transferFirst (e : Boundary c p s) (l : Live c p s t 15) :
    Edge c 15 t (enterFirst c.base t) ∧ Stable p s (enterFirst c.base t) := by
  have prep : Stable p s (prepared c.base 15 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 15 t).regs.get? .PC = some (sitePC c.base 15) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 15 + (2096244#21).signExtend 64 = firstPC c.base := by
    change c.base + 60#64 + (2096244#21).signExtend 64 = c.base-848
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 15 + (2096244#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.findEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 15 t) (sitePC c.base 15) (sequentialTarget c.base 15)
    (2096244#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFirst (b : Address) : sequentialTarget b 15 = b+64 := by
  change b + 60#64 + 4#64 = b + 64#64
  rw [BitVec.add_assoc]; rfl

theorem enterFirst_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFirst b s).regs.get? r = s.regs.get? r := by
  rw [enterFirst,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def otherPC (b : Address) := b-848
def enterOther (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 24 s) .nextPC (otherPC base)) .x1
    (sequentialTarget base 24)) .PC (otherPC base)

theorem transferOther (e : Boundary c p s) (l : Live c p s t 24) :
    Edge c 24 t (enterOther c.base t) ∧ Stable p s (enterOther c.base t) := by
  have prep : Stable p s (prepared c.base 24 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 24 t).regs.get? .PC = some (sitePC c.base 24) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 24 + (2096208#21).signExtend 64 = otherPC c.base := by
    change c.base + 96#64 + (2096208#21).signExtend 64 = c.base-848
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 24 + (2096208#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.findEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 24 t) (sitePC c.base 24) (sequentialTarget c.base 24)
    (2096208#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkOther (b : Address) : sequentialTarget b 24 = b+100 := by
  change b + 96#64 + 4#64 = b + 100#64
  rw [BitVec.add_assoc]; rfl

theorem enterOther_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterOther b s).regs.get? r = s.regs.get? r := by
  rw [enterOther,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def makePC (b : Address) := b-1888
def enterMake (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 43 s) .nextPC (makePC base)) .x1
    (sequentialTarget base 43)) .PC (makePC base)

theorem transferMake (e : Boundary c p s) (l : Live c p s t 43) :
    Edge c 43 t (enterMake c.base t) ∧ Stable p s (enterMake c.base t) := by
  have prep : Stable p s (prepared c.base 43 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 43 t).regs.get? .PC = some (sitePC c.base 43) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 43 + (2095092#21).signExtend 64 = makePC c.base := by
    change c.base + 172#64 + (2095092#21).signExtend 64 = c.base-1888
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 43 + (2095092#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.makeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 43 t) (sitePC c.base 43) (sequentialTarget c.base 43)
    (2095092#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkMake (b : Address) : sequentialTarget b 43 = b+176 := by
  change b + 172#64 + 4#64 = b + 176#64
  rw [BitVec.add_assoc]; rfl

theorem enterMake_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterMake b s).regs.get? r = s.regs.get? r := by
  rw [enterMake,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def resetPC (b : Address) := b-768
def enterReset (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 58 s) .nextPC (resetPC base)) .x1
    (sequentialTarget base 58)) .PC (resetPC base)

theorem transferReset (e : Boundary c p s) (l : Live c p s t 58) :
    Edge c 58 t (enterReset c.base t) ∧ Stable p s (enterReset c.base t) := by
  have prep : Stable p s (prepared c.base 58 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 58 t).regs.get? .PC = some (sitePC c.base 58) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 58 + (2096152#21).signExtend 64 = resetPC c.base := by
    change c.base + 232#64 + (2096152#21).signExtend 64 = c.base-768
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 58 + (2096152#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.resetEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 58 t) (sitePC c.base 58) (sequentialTarget c.base 58)
    (2096152#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReset (b : Address) : sequentialTarget b 58 = b+236 := by
  change b + 232#64 + 4#64 = b + 236#64
  rw [BitVec.add_assoc]; rfl

theorem enterReset_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReset b s).regs.get? r = s.regs.get? r := by
  rw [enterReset,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.YamuxStream.RISCV64
