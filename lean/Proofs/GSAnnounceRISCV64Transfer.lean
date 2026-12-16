import Proofs.GSAnnounceRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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


def checkPC (b : Address) := b-6880
def enterCheck (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 23 s) .nextPC (checkPC base)) .x1
    (sequentialTarget base 23)) .PC (checkPC base)

theorem transferCheck (e : Boundary c p s) (l : Live c p s t 23) :
    Edge c 23 t (enterCheck c.base t) ∧ Stable p s (enterCheck c.base t) := by
  have prep : Stable p s (prepared c.base 23 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 23 t).regs.get? .PC = some (sitePC c.base 23) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 23 + (-6972#21).signExtend 64 = checkPC c.base := by
    change c.base + 92#64 + (-6972#21).signExtend 64 = c.base - 6880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 23 + (-6972#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.probeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 23 t) (sitePC c.base 23) (sequentialTarget c.base 23)
    (-6972#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCheck (b : Address) : sequentialTarget b 23 = b+96 := by
  change b + 92#64 + 4#64 = b + 96#64
  rw [BitVec.add_assoc]; rfl

theorem enterCheck_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCheck b s).regs.get? r = s.regs.get? r := by
  rw [enterCheck,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def sendPC (b : Address) := b-3072
def enterSend (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 28 s) .nextPC (sendPC base)) .x1
    (sequentialTarget base 28)) .PC (sendPC base)

theorem transferSend (e : Boundary c p s) (l : Live c p s t 28) :
    Edge c 28 t (enterSend c.base t) ∧ Stable p s (enterSend c.base t) := by
  have prep : Stable p s (prepared c.base 28 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 28 t).regs.get? .PC = some (sitePC c.base 28) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 28 + (-3184#21).signExtend 64 = sendPC c.base := by
    change c.base + 112#64 + (-3184#21).signExtend 64 = c.base - 3072
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 28 + (-3184#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.targetEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 28 t) (sitePC c.base 28) (sequentialTarget c.base 28)
    (-3184#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSend (b : Address) : sequentialTarget b 28 = b+116 := by
  change b + 112#64 + 4#64 = b + 116#64
  rw [BitVec.add_assoc]; rfl

theorem enterSend_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSend b s).regs.get? r = s.regs.get? r := by
  rw [enterSend,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




end Libp2p.GSAnnounce.RISCV64
