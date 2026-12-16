import Proofs.GSSendIdsRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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


def reservePC (b : Address) := b+38384
def enterReserve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 15 s) .nextPC (reservePC base)) .x1
    (sequentialTarget base 15)) .PC (reservePC base)

theorem transferReserve (e : Boundary c p s) (l : Live c p s t 15) :
    Edge c 15 t (enterReserve c.base t) ∧ Stable p s (enterReserve c.base t) := by
  have prep : Stable p s (prepared c.base 15 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 15 t).regs.get? .PC = some (sitePC c.base 15) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 15 + (38324#21).signExtend 64 = reservePC c.base := by
    change c.base + 60#64 + (38324#21).signExtend 64 = c.base + 38384
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 15 + (38324#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.reserveLayout.even 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 15 t) (sitePC c.base 15) (sequentialTarget c.base 15)
    (38324#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReserve (b : Address) : sequentialTarget b 15 = b+64 := by
  change b + 60#64 + 4#64 = b + 64#64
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


def publishPC (b : Address) := b-1840
def enterPublish (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 53 s) .nextPC (publishPC base)) .x1
    (sequentialTarget base 53)) .PC (publishPC base)

theorem transferPublish (e : Boundary c p s) (l : Live c p s t 53) :
    Edge c 53 t (enterPublish c.base t) ∧ Stable p s (enterPublish c.base t) := by
  have prep : Stable p s (prepared c.base 53 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 53 t).regs.get? .PC = some (sitePC c.base 53) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 53 + (-2052#21).signExtend 64 = publishPC c.base := by
    change c.base + 212#64 + (-2052#21).signExtend 64 = c.base - 1840
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 53 + (-2052#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.publishLayout.even 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 53 t) (sitePC c.base 53) (sequentialTarget c.base 53)
    (-2052#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkPublish (b : Address) : sequentialTarget b 53 = b+216 := by
  change b + 212#64 + 4#64 = b + 216#64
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



end Libp2p.GSSendIds.RISCV64
