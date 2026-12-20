import Proofs.RpcMsgRISCV64Recorded
import Proofs.RpcMsgRISCV64Flow
noncomputable section
namespace Libp2p.RpcMsg.RISCV64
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

def nextFieldPC (b : Address) := b-528
def enterNextField (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 36 s) .nextPC (nextFieldPC base)) .x1
    (sequentialTarget base 36)) .PC (nextFieldPC base)

theorem transferNextField (e : Boundary c p s) (l : Live c p s t 36) :
    Edge c 36 t (enterNextField c.base t) ∧ Stable p s (enterNextField c.base t) := by
  have prep : Stable p s (prepared c.base 36 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 36 t).regs.get? .PC = some (sitePC c.base 36) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 36 + (2096480#21).signExtend 64 = nextFieldPC c.base := by
    change c.base + 144#64 + (2096480#21).signExtend 64 = c.base -528
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 36 + (2096480#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-528) (by decide)
    unfold nextFieldPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 36 t) (sitePC c.base 36) (sequentialTarget c.base 36)
    (2096480#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkNextField (b : Address) : sequentialTarget b 36 = b+148 := by
  change b + 144#64 + 4#64 = b + 148#64
  rw [BitVec.add_assoc]; rfl

theorem enterNextField_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterNextField b s).regs.get? r = s.regs.get? r := by
  rw [enterNextField,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def digestPC (b : Address) := b-63776
def enterDigest (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 92 s) .nextPC (digestPC base)) .x1
    (sequentialTarget base 92)) .PC (digestPC base)

theorem transferDigest (e : Boundary c p s) (l : Live c p s t 92) :
    Edge c 92 t (enterDigest c.base t) ∧ Stable p s (enterDigest c.base t) := by
  have prep : Stable p s (prepared c.base 92 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 92 t).regs.get? .PC = some (sitePC c.base 92) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 92 + (2033008#21).signExtend 64 = digestPC c.base := by
    change c.base + 368#64 + (2033008#21).signExtend 64 = c.base -63776
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 92 + (2033008#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-63776) (by decide)
    unfold digestPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 92 t) (sitePC c.base 92) (sequentialTarget c.base 92)
    (2033008#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDigest (b : Address) : sequentialTarget b 92 = b+372 := by
  change b + 368#64 + 4#64 = b + 372#64
  rw [BitVec.add_assoc]; rfl

theorem enterDigest_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDigest b s).regs.get? r = s.regs.get? r := by
  rw [enterDigest,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def findPC (b : Address) := b-28704
def enterFind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 96 s) .nextPC (findPC base)) .x1
    (sequentialTarget base 96)) .PC (findPC base)

theorem transferFind (e : Boundary c p s) (l : Live c p s t 96) :
    Edge c 96 t (enterFind c.base t) ∧ Stable p s (enterFind c.base t) := by
  have prep : Stable p s (prepared c.base 96 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 96 t).regs.get? .PC = some (sitePC c.base 96) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 96 + (2068064#21).signExtend 64 = findPC c.base := by
    change c.base + 384#64 + (2068064#21).signExtend 64 = c.base -28704
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 96 + (2068064#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-28704) (by decide)
    unfold findPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 96 t) (sitePC c.base 96) (sequentialTarget c.base 96)
    (2068064#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFind (b : Address) : sequentialTarget b 96 = b+388 := by
  change b + 384#64 + 4#64 = b + 388#64
  rw [BitVec.add_assoc]; rfl

theorem enterFind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFind b s).regs.get? r = s.regs.get? r := by
  rw [enterFind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def invalidPC (b : Address) := b+4752
def enterInvalid (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 135 s) .nextPC (invalidPC base)) .x1
    (sequentialTarget base 135)) .PC (invalidPC base)

theorem transferInvalid (e : Boundary c p s) (l : Live c p s t 135) :
    Edge c 135 t (enterInvalid c.base t) ∧ Stable p s (enterInvalid c.base t) := by
  have prep : Stable p s (prepared c.base 135 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 135 t).regs.get? .PC = some (sitePC c.base 135) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 135 + (4212#21).signExtend 64 = invalidPC c.base := by
    change c.base + 540#64 + (4212#21).signExtend 64 = c.base +4752
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 135 + (4212#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (4752) (by decide)
    unfold invalidPC; exact z
  have ex := execute_call (prepared c.base 135 t) (sitePC c.base 135) (sequentialTarget c.base 135)
    (4212#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkInvalid (b : Address) : sequentialTarget b 135 = b+544 := by
  change b + 540#64 + 4#64 = b + 544#64
  rw [BitVec.add_assoc]; rfl

theorem enterInvalid_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterInvalid b s).regs.get? r = s.regs.get? r := by
  rw [enterInvalid,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def allocPC (b : Address) := b+10736
def enterAlloc (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 175 s) .nextPC (allocPC base)) .x1
    (sequentialTarget base 175)) .PC (allocPC base)

theorem transferAlloc (e : Boundary c p s) (l : Live c p s t 175) :
    Edge c 175 t (enterAlloc c.base t) ∧ Stable p s (enterAlloc c.base t) := by
  have prep : Stable p s (prepared c.base 175 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 175 t).regs.get? .PC = some (sitePC c.base 175) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 175 + (10036#21).signExtend 64 = allocPC c.base := by
    change c.base + 700#64 + (10036#21).signExtend 64 = c.base +10736
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 175 + (10036#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (10736) (by decide)
    unfold allocPC; exact z
  have ex := execute_call (prepared c.base 175 t) (sitePC c.base 175) (sequentialTarget c.base 175)
    (10036#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAlloc (b : Address) : sequentialTarget b 175 = b+704 := by
  change b + 700#64 + 4#64 = b + 704#64
  rw [BitVec.add_assoc]; rfl

theorem enterAlloc_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAlloc b s).regs.get? r = s.regs.get? r := by
  rw [enterAlloc,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.RpcMsg.RISCV64
