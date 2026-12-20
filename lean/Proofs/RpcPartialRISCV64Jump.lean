import Proofs.RpcPartialRISCV64Recorded
import Proofs.RpcPartialRISCV64Flow
noncomputable section
namespace Libp2p.RpcPartial.RISCV64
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

def nextFieldPC (b : Address) := b-25568
def enterNextField (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 45 s) .nextPC (nextFieldPC base)) .x1
    (sequentialTarget base 45)) .PC (nextFieldPC base)

theorem transferNextField (e : Boundary c p s) (l : Live c p s t 45) :
    Edge c 45 t (enterNextField c.base t) ∧ Stable p s (enterNextField c.base t) := by
  have prep : Stable p s (prepared c.base 45 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 45 t).regs.get? .PC = some (sitePC c.base 45) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 45 + (2071404#21).signExtend 64 = nextFieldPC c.base := by
    change c.base + 180#64 + (2071404#21).signExtend 64 = c.base -25568
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 45 + (2071404#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-25568) (by decide)
    unfold nextFieldPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 45 t) (sitePC c.base 45) (sequentialTarget c.base 45)
    (2071404#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkNextField (b : Address) : sequentialTarget b 45 = b+184 := by
  change b + 180#64 + 4#64 = b + 184#64
  rw [BitVec.add_assoc]; rfl

theorem enterNextField_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterNextField b s).regs.get? r = s.regs.get? r := by
  rw [enterNextField,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def digestPC (b : Address) := b-88816
def enterDigest (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 104 s) .nextPC (digestPC base)) .x1
    (sequentialTarget base 104)) .PC (digestPC base)

theorem transferDigest (e : Boundary c p s) (l : Live c p s t 104) :
    Edge c 104 t (enterDigest c.base t) ∧ Stable p s (enterDigest c.base t) := by
  have prep : Stable p s (prepared c.base 104 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 104 t).regs.get? .PC = some (sitePC c.base 104) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 104 + (2007920#21).signExtend 64 = digestPC c.base := by
    change c.base + 416#64 + (2007920#21).signExtend 64 = c.base -88816
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 104 + (2007920#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-88816) (by decide)
    unfold digestPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 104 t) (sitePC c.base 104) (sequentialTarget c.base 104)
    (2007920#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDigest (b : Address) : sequentialTarget b 104 = b+420 := by
  change b + 416#64 + 4#64 = b + 420#64
  rw [BitVec.add_assoc]; rfl

theorem enterDigest_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDigest b s).regs.get? r = s.regs.get? r := by
  rw [enterDigest,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def findPC (b : Address) := b-53744
def enterFind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 108 s) .nextPC (findPC base)) .x1
    (sequentialTarget base 108)) .PC (findPC base)

theorem transferFind (e : Boundary c p s) (l : Live c p s t 108) :
    Edge c 108 t (enterFind c.base t) ∧ Stable p s (enterFind c.base t) := by
  have prep : Stable p s (prepared c.base 108 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 108 t).regs.get? .PC = some (sitePC c.base 108) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 108 + (2042976#21).signExtend 64 = findPC c.base := by
    change c.base + 432#64 + (2042976#21).signExtend 64 = c.base -53744
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 108 + (2042976#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-53744) (by decide)
    unfold findPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 108 t) (sitePC c.base 108) (sequentialTarget c.base 108)
    (2042976#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFind (b : Address) : sequentialTarget b 108 = b+436 := by
  change b + 432#64 + 4#64 = b + 436#64
  rw [BitVec.add_assoc]; rfl

theorem enterFind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFind b s).regs.get? r = s.regs.get? r := by
  rw [enterFind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def reservePC (b : Address) := b-87824
def enterReserve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 153 s) .nextPC (reservePC base)) .x1
    (sequentialTarget base 153)) .PC (reservePC base)

theorem transferReserve (e : Boundary c p s) (l : Live c p s t 153) :
    Edge c 153 t (enterReserve c.base t) ∧ Stable p s (enterReserve c.base t) := by
  have prep : Stable p s (prepared c.base 153 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 153 t).regs.get? .PC = some (sitePC c.base 153) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 153 + (2008716#21).signExtend 64 = reservePC c.base := by
    change c.base + 612#64 + (2008716#21).signExtend 64 = c.base -87824
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 153 + (2008716#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-87824) (by decide)
    unfold reservePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 153 t) (sitePC c.base 153) (sequentialTarget c.base 153)
    (2008716#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReserve (b : Address) : sequentialTarget b 153 = b+616 := by
  change b + 612#64 + 4#64 = b + 616#64
  rw [BitVec.add_assoc]; rfl

theorem enterReserve_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReserve b s).regs.get? r = s.regs.get? r := by
  rw [enterReserve,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.RpcPartial.RISCV64
