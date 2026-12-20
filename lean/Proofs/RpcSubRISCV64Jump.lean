import Proofs.RpcSubRISCV64Recorded
import Proofs.RpcSubRISCV64Flow
noncomputable section
namespace Libp2p.RpcSub.RISCV64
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

def nextFieldPC (b : Address) := b-22928
def enterNextField (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 35 s) .nextPC (nextFieldPC base)) .x1
    (sequentialTarget base 35)) .PC (nextFieldPC base)

theorem transferNextField (e : Boundary c p s) (l : Live c p s t 35) :
    Edge c 35 t (enterNextField c.base t) ∧ Stable p s (enterNextField c.base t) := by
  have prep : Stable p s (prepared c.base 35 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 35 t).regs.get? .PC = some (sitePC c.base 35) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 35 + (2074084#21).signExtend 64 = nextFieldPC c.base := by
    change c.base + 140#64 + (2074084#21).signExtend 64 = c.base -22928
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 35 + (2074084#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-22928) (by decide)
    unfold nextFieldPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 35 t) (sitePC c.base 35) (sequentialTarget c.base 35)
    (2074084#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkNextField (b : Address) : sequentialTarget b 35 = b+144 := by
  change b + 140#64 + 4#64 = b + 144#64
  rw [BitVec.add_assoc]; rfl

theorem enterNextField_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterNextField b s).regs.get? r = s.regs.get? r := by
  rw [enterNextField,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def digestPC (b : Address) := b-86176
def enterDigest (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 96 s) .nextPC (digestPC base)) .x1
    (sequentialTarget base 96)) .PC (digestPC base)

theorem transferDigest (e : Boundary c p s) (l : Live c p s t 96) :
    Edge c 96 t (enterDigest c.base t) ∧ Stable p s (enterDigest c.base t) := by
  have prep : Stable p s (prepared c.base 96 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 96 t).regs.get? .PC = some (sitePC c.base 96) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 96 + (2010592#21).signExtend 64 = digestPC c.base := by
    change c.base + 384#64 + (2010592#21).signExtend 64 = c.base -86176
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 96 + (2010592#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-86176) (by decide)
    unfold digestPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 96 t) (sitePC c.base 96) (sequentialTarget c.base 96)
    (2010592#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDigest (b : Address) : sequentialTarget b 96 = b+388 := by
  change b + 384#64 + 4#64 = b + 388#64
  rw [BitVec.add_assoc]; rfl

theorem enterDigest_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDigest b s).regs.get? r = s.regs.get? r := by
  rw [enterDigest,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def findPC (b : Address) := b-51104
def enterFind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 100 s) .nextPC (findPC base)) .x1
    (sequentialTarget base 100)) .PC (findPC base)

theorem transferFind (e : Boundary c p s) (l : Live c p s t 100) :
    Edge c 100 t (enterFind c.base t) ∧ Stable p s (enterFind c.base t) := by
  have prep : Stable p s (prepared c.base 100 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 100 t).regs.get? .PC = some (sitePC c.base 100) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 100 + (2045648#21).signExtend 64 = findPC c.base := by
    change c.base + 400#64 + (2045648#21).signExtend 64 = c.base -51104
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 100 + (2045648#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-51104) (by decide)
    unfold findPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 100 t) (sitePC c.base 100) (sequentialTarget c.base 100)
    (2045648#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFind (b : Address) : sequentialTarget b 100 = b+404 := by
  change b + 400#64 + 4#64 = b + 404#64
  rw [BitVec.add_assoc]; rfl

theorem enterFind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFind b s).regs.get? r = s.regs.get? r := by
  rw [enterFind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def notifyPC (b : Address) := b-42880
def enterNotify (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 145 s) .nextPC (notifyPC base)) .x1
    (sequentialTarget base 145)) .PC (notifyPC base)

theorem transferNotify (e : Boundary c p s) (l : Live c p s t 145) :
    Edge c 145 t (enterNotify c.base t) ∧ Stable p s (enterNotify c.base t) := by
  have prep : Stable p s (prepared c.base 145 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 145 t).regs.get? .PC = some (sitePC c.base 145) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 145 + (2053692#21).signExtend 64 = notifyPC c.base := by
    change c.base + 580#64 + (2053692#21).signExtend 64 = c.base -42880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 145 + (2053692#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-42880) (by decide)
    unfold notifyPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 145 t) (sitePC c.base 145) (sequentialTarget c.base 145)
    (2053692#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkNotify (b : Address) : sequentialTarget b 145 = b+584 := by
  change b + 580#64 + 4#64 = b + 584#64
  rw [BitVec.add_assoc]; rfl

theorem enterNotify_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterNotify b s).regs.get? r = s.regs.get? r := by
  rw [enterNotify,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def removePC (b : Address) := b-38400
def enterRemove (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 209 s) .nextPC (removePC base)) .x1
    (sequentialTarget base 209)) .PC (removePC base)

theorem transferRemove (e : Boundary c p s) (l : Live c p s t 209) :
    Edge c 209 t (enterRemove c.base t) ∧ Stable p s (enterRemove c.base t) := by
  have prep : Stable p s (prepared c.base 209 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 209 t).regs.get? .PC = some (sitePC c.base 209) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 209 + (2057916#21).signExtend 64 = removePC c.base := by
    change c.base + 836#64 + (2057916#21).signExtend 64 = c.base -38400
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 209 + (2057916#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-38400) (by decide)
    unfold removePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 209 t) (sitePC c.base 209) (sequentialTarget c.base 209)
    (2057916#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRemove (b : Address) : sequentialTarget b 209 = b+840 := by
  change b + 836#64 + 4#64 = b + 840#64
  rw [BitVec.add_assoc]; rfl

theorem enterRemove_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRemove b s).regs.get? r = s.regs.get? r := by
  rw [enterRemove,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.RpcSub.RISCV64
