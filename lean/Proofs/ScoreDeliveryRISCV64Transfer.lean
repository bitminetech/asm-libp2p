import Proofs.ScoreDeliveryRISCV64Branch
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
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


def counterPC (b : Address) := b-368
def enterCounter (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 41 s) .nextPC (counterPC base)) .x1
    (sequentialTarget base 41)) .PC (counterPC base)

theorem transferCounter (e : Boundary c p s) (l : Live c p s t 41) :
    Edge c 41 t (enterCounter c.base t) ∧ Stable p s (enterCounter c.base t) := by
  have prep : Stable p s (prepared c.base 41 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 41 t).regs.get? .PC = some (sitePC c.base 41) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 41 + (-532#21).signExtend 64 = counterPC c.base := by
    change c.base + 164#64 + (-532#21).signExtend 64 = c.base - 368
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 41 + (-532#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-368) (by decide)
    unfold counterPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 41 t) (sitePC c.base 41) (sequentialTarget c.base 41)
    (-532#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCounter (b : Address) : sequentialTarget b 41 = b+168 := by
  change b + 164#64 + 4#64 = b + 168#64
  rw [BitVec.add_assoc]; rfl

theorem enterCounter_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCounter b s).regs.get? r = s.regs.get? r := by
  rw [enterCounter,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




end Libp2p.ScoreDelivery.RISCV64
