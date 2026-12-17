import Proofs.StreamFreeRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg14 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put14 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 350000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def queuePC (b : Address) := b-53568
def enterQueue (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 4 s) .nextPC (queuePC base)) .x1
    (sequentialTarget base 4)) .PC (queuePC base)

theorem transferQueue (e : Boundary c p s) (l : Live c p s t 4) :
    Edge c 4 t (enterQueue c.base t) ∧ Stable p s (enterQueue c.base t) := by
  have prep : Stable p s (prepared c.base 4 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 4 t).regs.get? .PC = some (sitePC c.base 4) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 4 + (2043568#21).signExtend 64 = queuePC c.base := by
    change c.base + 16#64 + (2043568#21).signExtend 64 = c.base-53568
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 4 + (2043568#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.queueEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 4 t) (sitePC c.base 4) (sequentialTarget c.base 4)
    (2043568#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkQueue (b : Address) : sequentialTarget b 4 = b+20 := by
  change b + 16#64 + 4#64 = b + 20#64
  rw [BitVec.add_assoc]; rfl

theorem enterQueue_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterQueue b s).regs.get? r = s.regs.get? r := by
  rw [enterQueue,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def rpcPC (b : Address) := b-79312
def enterRpc (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 8 s) .nextPC (rpcPC base)) .x1
    (sequentialTarget base 8)) .PC (rpcPC base)

theorem transferRpc (e : Boundary c p s) (l : Live c p s t 8) :
    Edge c 8 t (enterRpc c.base t) ∧ Stable p s (enterRpc c.base t) := by
  have prep : Stable p s (prepared c.base 8 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 8 t).regs.get? .PC = some (sitePC c.base 8) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 8 + (2017808#21).signExtend 64 = rpcPC c.base := by
    change c.base + 32#64 + (2017808#21).signExtend 64 = c.base-79312
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 8 + (2017808#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.freeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 8 t) (sitePC c.base 8) (sequentialTarget c.base 8)
    (2017808#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRpc (b : Address) : sequentialTarget b 8 = b+36 := by
  change b + 32#64 + 4#64 = b + 36#64
  rw [BitVec.add_assoc]; rfl

theorem enterRpc_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRpc b s).regs.get? r = s.regs.get? r := by
  rw [enterRpc,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




def propsPC (b : Address) := b-79312
def enterProps (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 12 s) .nextPC (propsPC base)) .x1
    (sequentialTarget base 12)) .PC (propsPC base)

theorem transferProps (e : Boundary c p s) (l : Live c p s t 12) :
    Edge c 12 t (enterProps c.base t) ∧ Stable p s (enterProps c.base t) := by
  have prep : Stable p s (prepared c.base 12 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 12 t).regs.get? .PC = some (sitePC c.base 12) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 12 + (2017792#21).signExtend 64 = propsPC c.base := by
    change c.base + 48#64 + (2017792#21).signExtend 64 = c.base-79312
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 12 + (2017792#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.freeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 12 t) (sitePC c.base 12) (sequentialTarget c.base 12)
    (2017792#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkProps (b : Address) : sequentialTarget b 12 = b+52 := by
  change b + 48#64 + 4#64 = b + 52#64
  rw [BitVec.add_assoc]; rfl

theorem enterProps_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterProps b s).regs.get? r = s.regs.get? r := by
  rw [enterProps,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next





end Libp2p.StreamFree.RISCV64
