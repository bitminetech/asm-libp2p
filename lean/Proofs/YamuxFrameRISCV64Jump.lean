import Proofs.YamuxFrameRISCV64Recorded
import Proofs.YamuxFrameRISCV64Flow
noncomputable section
namespace Libp2p.YamuxFrame.RISCV64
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

def choosePC (b : Address) := b-61568
def enterChoose (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 79 s) .nextPC (choosePC base)) .x1
    (sequentialTarget base 79)) .PC (choosePC base)

theorem transferChoose (e : Boundary c p s) (l : Live c p s t 79) :
    Edge c 79 t (enterChoose c.base t) ∧ Stable p s (enterChoose c.base t) := by
  have prep : Stable p s (prepared c.base 79 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 79 t).regs.get? .PC = some (sitePC c.base 79) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 79 + (2035268#21).signExtend 64 = choosePC c.base := by
    change c.base + 316#64 + (2035268#21).signExtend 64 = c.base -61568
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 79 + (2035268#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-61568) (by decide)
    unfold choosePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 79 t) (sitePC c.base 79) (sequentialTarget c.base 79)
    (2035268#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkChoose (b : Address) : sequentialTarget b 79 = b+320 := by
  change b + 316#64 + 4#64 = b + 320#64
  rw [BitVec.add_assoc]; rfl

theorem enterChoose_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterChoose b s).regs.get? r = s.regs.get? r := by
  rw [enterChoose,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def slotIndexPC (b : Address) := b-68192
def enterSlotIndex (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 91 s) .nextPC (slotIndexPC base)) .x1
    (sequentialTarget base 91)) .PC (slotIndexPC base)

theorem transferSlotIndex (e : Boundary c p s) (l : Live c p s t 91) :
    Edge c 91 t (enterSlotIndex c.base t) ∧ Stable p s (enterSlotIndex c.base t) := by
  have prep : Stable p s (prepared c.base 91 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 91 t).regs.get? .PC = some (sitePC c.base 91) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 91 + (2028596#21).signExtend 64 = slotIndexPC c.base := by
    change c.base + 364#64 + (2028596#21).signExtend 64 = c.base -68192
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 91 + (2028596#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-68192) (by decide)
    unfold slotIndexPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 91 t) (sitePC c.base 91) (sequentialTarget c.base 91)
    (2028596#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSlotIndex (b : Address) : sequentialTarget b 91 = b+368 := by
  change b + 364#64 + 4#64 = b + 368#64
  rw [BitVec.add_assoc]; rfl

theorem enterSlotIndex_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSlotIndex b s).regs.get? r = s.regs.get? r := by
  rw [enterSlotIndex,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def finishFramePC (b : Address) := b-8048
def enterFinishFrame (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 197 s) .nextPC (finishFramePC base)) .x1
    (sequentialTarget base 197)) .PC (finishFramePC base)

theorem transferFinishFrame (e : Boundary c p s) (l : Live c p s t 197) :
    Edge c 197 t (enterFinishFrame c.base t) ∧ Stable p s (enterFinishFrame c.base t) := by
  have prep : Stable p s (prepared c.base 197 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 197 t).regs.get? .PC = some (sitePC c.base 197) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 197 + (2088316#21).signExtend 64 = finishFramePC c.base := by
    change c.base + 788#64 + (2088316#21).signExtend 64 = c.base -8048
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 197 + (2088316#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-8048) (by decide)
    unfold finishFramePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 197 t) (sitePC c.base 197) (sequentialTarget c.base 197)
    (2088316#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFinishFrame (b : Address) : sequentialTarget b 197 = b+792 := by
  change b + 788#64 + 4#64 = b + 792#64
  rw [BitVec.add_assoc]; rfl

theorem enterFinishFrame_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFinishFrame b s).regs.get? r = s.regs.get? r := by
  rw [enterFinishFrame,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def failPC (b : Address) := b-62304
def enterFail (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 249 s) .nextPC (failPC base)) .x1
    (sequentialTarget base 249)) .PC (failPC base)

theorem transferFail (e : Boundary c p s) (l : Live c p s t 249) :
    Edge c 249 t (enterFail c.base t) ∧ Stable p s (enterFail c.base t) := by
  have prep : Stable p s (prepared c.base 249 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 249 t).regs.get? .PC = some (sitePC c.base 249) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 249 + (2033852#21).signExtend 64 = failPC c.base := by
    change c.base + 996#64 + (2033852#21).signExtend 64 = c.base -62304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 249 + (2033852#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-62304) (by decide)
    unfold failPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 249 t) (sitePC c.base 249) (sequentialTarget c.base 249)
    (2033852#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkFail (b : Address) : sequentialTarget b 249 = b+1000 := by
  change b + 996#64 + 4#64 = b + 1000#64
  rw [BitVec.add_assoc]; rfl

theorem enterFail_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterFail b s).regs.get? r = s.regs.get? r := by
  rw [enterFail,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.YamuxFrame.RISCV64
