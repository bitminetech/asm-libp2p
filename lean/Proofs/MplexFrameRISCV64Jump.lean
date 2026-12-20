import Proofs.MplexFrameRISCV64Recorded
import Proofs.MplexFrameRISCV64Flow
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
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

def findPC (b : Address) := b-63600
def enterFind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 35 s) .nextPC (findPC base)) .x1
    (sequentialTarget base 35)) .PC (findPC base)

theorem transferFind (e : Boundary c p s) (l : Live c p s t 35) :
    Edge c 35 t (enterFind c.base t) ∧ Stable p s (enterFind c.base t) := by
  have prep : Stable p s (prepared c.base 35 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 35 t).regs.get? .PC = some (sitePC c.base 35) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 35 + (2033412#21).signExtend 64 = findPC c.base := by
    change c.base + 140#64 + (2033412#21).signExtend 64 = c.base -63600
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 35 + (2033412#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-63600) (by decide)
    unfold findPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 35 t) (sitePC c.base 35) (sequentialTarget c.base 35)
    (2033412#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFind (b : Address) : sequentialTarget b 35 = b+144 := by
  change b + 140#64 + 4#64 = b + 144#64
  rw [BitVec.add_assoc]; rfl

theorem enterFind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFind b s).regs.get? r = s.regs.get? r := by
  rw [enterFind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def createPC (b : Address) := b-64640
def enterCreate (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 47 s) .nextPC (createPC base)) .x1
    (sequentialTarget base 47)) .PC (createPC base)

theorem transferCreate (e : Boundary c p s) (l : Live c p s t 47) :
    Edge c 47 t (enterCreate c.base t) ∧ Stable p s (enterCreate c.base t) := by
  have prep : Stable p s (prepared c.base 47 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 47 t).regs.get? .PC = some (sitePC c.base 47) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 47 + (2032324#21).signExtend 64 = createPC c.base := by
    change c.base + 188#64 + (2032324#21).signExtend 64 = c.base -64640
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 47 + (2032324#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-64640) (by decide)
    unfold createPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 47 t) (sitePC c.base 47) (sequentialTarget c.base 47)
    (2032324#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCreate (b : Address) : sequentialTarget b 47 = b+192 := by
  change b + 188#64 + 4#64 = b + 192#64
  rw [BitVec.add_assoc]; rfl

theorem enterCreate_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCreate b s).regs.get? r = s.regs.get? r := by
  rw [enterCreate,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def resetPC (b : Address) := b-63520
def enterReset (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 61 s) .nextPC (resetPC base)) .x1
    (sequentialTarget base 61)) .PC (resetPC base)

theorem transferReset (e : Boundary c p s) (l : Live c p s t 61) :
    Edge c 61 t (enterReset c.base t) ∧ Stable p s (enterReset c.base t) := by
  have prep : Stable p s (prepared c.base 61 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 61 t).regs.get? .PC = some (sitePC c.base 61) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 61 + (2033388#21).signExtend 64 = resetPC c.base := by
    change c.base + 244#64 + (2033388#21).signExtend 64 = c.base -63520
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 61 + (2033388#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-63520) (by decide)
    unfold resetPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 61 t) (sitePC c.base 61) (sequentialTarget c.base 61)
    (2033388#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReset (b : Address) : sequentialTarget b 61 = b+248 := by
  change b + 244#64 + 4#64 = b + 248#64
  rw [BitVec.add_assoc]; rfl

theorem enterReset_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReset b s).regs.get? r = s.regs.get? r := by
  rw [enterReset,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def slotIndexPC (b : Address) := b-69376
def enterSlotIndex (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 67 s) .nextPC (slotIndexPC base)) .x1
    (sequentialTarget base 67)) .PC (slotIndexPC base)

theorem transferSlotIndex (e : Boundary c p s) (l : Live c p s t 67) :
    Edge c 67 t (enterSlotIndex c.base t) ∧ Stable p s (enterSlotIndex c.base t) := by
  have prep : Stable p s (prepared c.base 67 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 67 t).regs.get? .PC = some (sitePC c.base 67) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 67 + (2027508#21).signExtend 64 = slotIndexPC c.base := by
    change c.base + 268#64 + (2027508#21).signExtend 64 = c.base -69376
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 67 + (2027508#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-69376) (by decide)
    unfold slotIndexPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 67 t) (sitePC c.base 67) (sequentialTarget c.base 67)
    (2027508#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSlotIndex (b : Address) : sequentialTarget b 67 = b+272 := by
  change b + 268#64 + 4#64 = b + 272#64
  rw [BitVec.add_assoc]; rfl

theorem enterSlotIndex_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSlotIndex b s).regs.get? r = s.regs.get? r := by
  rw [enterSlotIndex,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def finishFramePC (b : Address) := b-9232
def enterFinishFrame (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 177 s) .nextPC (finishFramePC base)) .x1
    (sequentialTarget base 177)) .PC (finishFramePC base)

theorem transferFinishFrame (e : Boundary c p s) (l : Live c p s t 177) :
    Edge c 177 t (enterFinishFrame c.base t) ∧ Stable p s (enterFinishFrame c.base t) := by
  have prep : Stable p s (prepared c.base 177 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 177 t).regs.get? .PC = some (sitePC c.base 177) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 177 + (2087212#21).signExtend 64 = finishFramePC c.base := by
    change c.base + 708#64 + (2087212#21).signExtend 64 = c.base -9232
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 177 + (2087212#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-9232) (by decide)
    unfold finishFramePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 177 t) (sitePC c.base 177) (sequentialTarget c.base 177)
    (2087212#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFinishFrame (b : Address) : sequentialTarget b 177 = b+712 := by
  change b + 708#64 + 4#64 = b + 712#64
  rw [BitVec.add_assoc]; rfl

theorem enterFinishFrame_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFinishFrame b s).regs.get? r = s.regs.get? r := by
  rw [enterFinishFrame,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def failPC (b : Address) := b-63488
def enterFail (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 183 s) .nextPC (failPC base)) .x1
    (sequentialTarget base 183)) .PC (failPC base)

theorem transferFail (e : Boundary c p s) (l : Live c p s t 183) :
    Edge c 183 t (enterFail c.base t) ∧ Stable p s (enterFail c.base t) := by
  have prep : Stable p s (prepared c.base 183 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 183 t).regs.get? .PC = some (sitePC c.base 183) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 183 + (2032932#21).signExtend 64 = failPC c.base := by
    change c.base + 732#64 + (2032932#21).signExtend 64 = c.base -63488
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 183 + (2032932#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-63488) (by decide)
    unfold failPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 183 t) (sitePC c.base 183) (sequentialTarget c.base 183)
    (2032932#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFail (b : Address) : sequentialTarget b 183 = b+736 := by
  change b + 732#64 + 4#64 = b + 736#64
  rw [BitVec.add_assoc]; rfl

theorem enterFail_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFail b s).regs.get? r = s.regs.get? r := by
  rw [enterFail,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.MplexFrame.RISCV64
