import Proofs.ScoreMeshLeaveRISCV64Delta
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64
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


def squarePC (b : Address) := b-11312
def enterSquare (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 145 s) .nextPC (squarePC base)) .x1
    (sequentialTarget base 145)) .PC (squarePC base)

theorem transferSquare (e : Boundary c p s) (l : Live c p s t 145) :
    Edge c 145 t (enterSquare c.base t) ∧ Stable p s (enterSquare c.base t) := by
  have prep : Stable p s (prepared c.base 145 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 145 t).regs.get? .PC = some (sitePC c.base 145) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 145 + (-11892#21).signExtend 64 = squarePC c.base := by
    change c.base + 580#64 + (-11892#21).signExtend 64 = c.base - 11312
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 145 + (-11892#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-11312) (by decide)
    unfold squarePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 145 t) (sitePC c.base 145) (sequentialTarget c.base 145)
    (-11892#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSquare (b : Address) : sequentialTarget b 145 = b+584 := by
  change b + 580#64 + 4#64 = b + 584#64
  rw [BitVec.add_assoc]; rfl

theorem enterSquare_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSquare b s).regs.get? r = s.regs.get? r := by
  rw [enterSquare,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




end Libp2p.ScoreMeshLeave.RISCV64
