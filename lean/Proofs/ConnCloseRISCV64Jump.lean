import Proofs.ConnCloseRISCV64Recorded
import Proofs.ConnCloseRISCV64Flow
noncomputable section
namespace Libp2p.ConnClose.RISCV64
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

def teardownPC (b : Address) := b+64144
def enterTeardown (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 13 s) .nextPC (teardownPC base)) .x1
    (sequentialTarget base 13)) .PC (teardownPC base)

theorem transferTeardown (e : Boundary c p s) (l : Live c p s t 13) :
    Edge c 13 t (enterTeardown c.base t) ∧ Stable p s (enterTeardown c.base t) := by
  have prep : Stable p s (prepared c.base 13 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 13 t).regs.get? .PC = some (sitePC c.base 13) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 13 + (64092#21).signExtend 64 = teardownPC c.base := by
    change c.base + 52#64 + (64092#21).signExtend 64 = c.base +64144
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 13 + (64092#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (64144) (by decide)
    unfold teardownPC; exact z
  have ex := execute_call (prepared c.base 13 t) (sitePC c.base 13) (sequentialTarget c.base 13)
    (64092#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkTeardown (b : Address) : sequentialTarget b 13 = b+56 := by
  change b + 52#64 + 4#64 = b + 56#64
  rw [BitVec.add_assoc]; rfl

theorem enterTeardown_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterTeardown b s).regs.get? r = s.regs.get? r := by
  rw [enterTeardown,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def makeHandlePC (b : Address) := b-624
def enterMakehandle (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (makeHandlePC base)) .x1
    (sequentialTarget base 27)) .PC (makeHandlePC base)

theorem transferMakehandle (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterMakehandle c.base t) ∧ Stable p s (enterMakehandle c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (2096420#21).signExtend 64 = makeHandlePC c.base := by
    change c.base + 108#64 + (2096420#21).signExtend 64 = c.base -624
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (2096420#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-624) (by decide)
    unfold makeHandlePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (2096420#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkMakehandle (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enterMakehandle_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterMakehandle b s).regs.get? r = s.regs.get? r := by
  rw [enterMakehandle,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def sendPC (b : Address) := b+160
def enterSend (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 34 s) .nextPC (sendPC base)) .x1
    (sequentialTarget base 34)) .PC (sendPC base)

theorem transferSend (e : Boundary c p s) (l : Live c p s t 34) :
    Edge c 34 t (enterSend c.base t) ∧ Stable p s (enterSend c.base t) := by
  have prep : Stable p s (prepared c.base 34 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 34 t).regs.get? .PC = some (sitePC c.base 34) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 34 + (24#21).signExtend 64 = sendPC c.base := by
    change c.base + 136#64 + (24#21).signExtend 64 = c.base +160
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 34 + (24#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (160) (by decide)
    unfold sendPC; exact z
  have ex := execute_call (prepared c.base 34 t) (sitePC c.base 34) (sequentialTarget c.base 34)
    (24#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSend (b : Address) : sequentialTarget b 34 = b+140 := by
  change b + 136#64 + 4#64 = b + 140#64
  rw [BitVec.add_assoc]; rfl

theorem enterSend_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSend b s).regs.get? r = s.regs.get? r := by
  rw [enterSend,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.ConnClose.RISCV64
