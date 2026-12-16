import Proofs.GSSendPruneRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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


def reservePC (b : Address) := b+38784
def enterReserve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 25 s) .nextPC (reservePC base)) .x1
    (sequentialTarget base 25)) .PC (reservePC base)

theorem transferReserve (e : Boundary c p s) (l : Live c p s t 25) :
    Edge c 25 t (enterReserve c.base t) ∧ Stable p s (enterReserve c.base t) := by
  have prep : Stable p s (prepared c.base 25 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 25 t).regs.get? .PC = some (sitePC c.base 25) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 25 + (38684#21).signExtend 64 = reservePC c.base := by
    change c.base + 100#64 + (38684#21).signExtend 64 = c.base + 38784
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 25 + (38684#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.reserveLayout.even 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 25 t) (sitePC c.base 25) (sequentialTarget c.base 25)
    (38684#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReserve (b : Address) : sequentialTarget b 25 = b+104 := by
  change b + 100#64 + 4#64 = b + 104#64
  rw [BitVec.add_assoc]; rfl

theorem enterReserve_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReserve b s).regs.get? r = s.regs.get? r := by
  rw [enterReserve,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next



structure ReserveArgs (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  mem : t.mem = (saved c p s).mem
  pc : t.regs.get? .PC = some c.reserve.base
  ra : t.regs.get? .x1 = some c.reserve.caller
  sp : t.regs.get? .x2 = some c.frame
  state : t.regs.get? .x10 = some c.state
  arg : t.regs.get? .x11 = some c.input


def publishPC (b : Address) := b-1440
def enterPublish (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 85 s) .nextPC (publishPC base)) .x1
    (sequentialTarget base 85)) .PC (publishPC base)

theorem transferPublish (e : Boundary c p s) (l : Live c p s t 85) :
    Edge c 85 t (enterPublish c.base t) ∧ Stable p s (enterPublish c.base t) := by
  have prep : Stable p s (prepared c.base 85 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 85 t).regs.get? .PC = some (sitePC c.base 85) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 85 + (-1780#21).signExtend 64 = publishPC c.base := by
    change c.base + 340#64 + (-1780#21).signExtend 64 = c.base - 1440
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 85 + (-1780#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.publishLayout.even 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 85 t) (sitePC c.base 85) (sequentialTarget c.base 85)
    (-1780#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkPublish (b : Address) : sequentialTarget b 85 = b+344 := by
  change b + 340#64 + 4#64 = b + 344#64
  rw [BitVec.add_assoc]; rfl

theorem enterPublish_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterPublish b s).regs.get? r = s.regs.get? r := by
  rw [enterPublish,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next



structure PublishArgs (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  mem : t.mem = (filled c p s).mem
  pc : t.regs.get? .PC = some c.publish.base
  ra : t.regs.get? .x1 = some c.publish.caller
  sp : t.regs.get? .x2 = some c.frame
  state : t.regs.get? .x10 = some c.state
  arg : t.regs.get? .x11 = some c.input



end Libp2p.GSSendPrune.RISCV64
