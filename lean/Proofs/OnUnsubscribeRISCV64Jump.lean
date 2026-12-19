import Proofs.OnUnsubscribeRISCV64Recorded
import Proofs.OnUnsubscribeRISCV64Flow
noncomputable section
namespace Libp2p.OnUnsubscribe.RISCV64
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

def prunePC (b : Address) := b-24112
def enterPrune (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 65 s) .nextPC (prunePC base)) .x1
    (sequentialTarget base 65)) .PC (prunePC base)

theorem transferPrune (e : Boundary c p s) (l : Live c p s t 65) :
    Edge c 65 t (enterPrune c.base t) ∧ Stable p s (enterPrune c.base t) := by
  have prep : Stable p s (prepared c.base 65 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 65 t).regs.get? .PC = some (sitePC c.base 65) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 65 + (2072780#21).signExtend 64 = prunePC c.base := by
    change c.base + 260#64 + (2072780#21).signExtend 64 = c.base -24112
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 65 + (2072780#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-24112) (by decide)
    unfold prunePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 65 t) (sitePC c.base 65) (sequentialTarget c.base 65)
    (2072780#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkPrune (b : Address) : sequentialTarget b 65 = b+264 := by
  change b + 260#64 + 4#64 = b + 264#64
  rw [BitVec.add_assoc]; rfl

theorem enterPrune_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterPrune b s).regs.get? r = s.regs.get? r := by
  rw [enterPrune,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def removePC (b : Address) := b-21904
def enterRemove (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 82 s) .nextPC (removePC base)) .x1
    (sequentialTarget base 82)) .PC (removePC base)

theorem transferRemove (e : Boundary c p s) (l : Live c p s t 82) :
    Edge c 82 t (enterRemove c.base t) ∧ Stable p s (enterRemove c.base t) := by
  have prep : Stable p s (prepared c.base 82 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 82 t).regs.get? .PC = some (sitePC c.base 82) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 82 + (2074920#21).signExtend 64 = removePC c.base := by
    change c.base + 328#64 + (2074920#21).signExtend 64 = c.base -21904
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 82 + (2074920#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-21904) (by decide)
    unfold removePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 82 t) (sitePC c.base 82) (sequentialTarget c.base 82)
    (2074920#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRemove (b : Address) : sequentialTarget b 82 = b+332 := by
  change b + 328#64 + 4#64 = b + 332#64
  rw [BitVec.add_assoc]; rfl

theorem enterRemove_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRemove b s).regs.get? r = s.regs.get? r := by
  rw [enterRemove,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def announcePC (b : Address) := b-27104
def enterAnnounce (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 96 s) .nextPC (announcePC base)) .x1
    (sequentialTarget base 96)) .PC (announcePC base)

theorem transferAnnounce (e : Boundary c p s) (l : Live c p s t 96) :
    Edge c 96 t (enterAnnounce c.base t) ∧ Stable p s (enterAnnounce c.base t) := by
  have prep : Stable p s (prepared c.base 96 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 96 t).regs.get? .PC = some (sitePC c.base 96) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 96 + (2069664#21).signExtend 64 = announcePC c.base := by
    change c.base + 384#64 + (2069664#21).signExtend 64 = c.base -27104
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 96 + (2069664#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-27104) (by decide)
    unfold announcePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 96 t) (sitePC c.base 96) (sequentialTarget c.base 96)
    (2069664#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAnnounce (b : Address) : sequentialTarget b 96 = b+388 := by
  change b + 384#64 + 4#64 = b + 388#64
  rw [BitVec.add_assoc]; rfl

theorem enterAnnounce_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAnnounce b s).regs.get? r = s.regs.get? r := by
  rw [enterAnnounce,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.OnUnsubscribe.RISCV64
