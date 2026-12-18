import Proofs.QOpenedRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.QOpened.RISCV64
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


def lookupPC (b : Address) := b-59648
def enterLookup (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 15 s) .nextPC (lookupPC base)) .x1
    (sequentialTarget base 15)) .PC (lookupPC base)

theorem transferLookup (e : Boundary c p s) (l : Live c p s t 15) :
    Edge c 15 t (enterLookup c.base t) ∧ Stable p s (enterLookup c.base t) := by
  have prep : Stable p s (prepared c.base 15 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 15 t).regs.get? .PC = some (sitePC c.base 15) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 15 + (2037444#21).signExtend 64 = lookupPC c.base := by
    change c.base + 60#64 + (2037444#21).signExtend 64 = c.base-59648
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 15 + (2037444#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.lookupEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 15 t) (sitePC c.base 15) (sequentialTarget c.base 15)
    (2037444#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkLookup (b : Address) : sequentialTarget b 15 = b+64 := by
  change b + 60#64 + 4#64 = b + 64#64
  rw [BitVec.add_assoc]; rfl

theorem enterLookup_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLookup b s).regs.get? r = s.regs.get? r := by
  rw [enterLookup,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def cancelPC (b : Address) := b-35168
def enterCancel (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 41 s) .nextPC (cancelPC base)) .x1
    (sequentialTarget base 41)) .PC (cancelPC base)

theorem transferCancel (e : Boundary c p s) (l : Live c p s t 41) :
    Edge c 41 t (enterCancel c.base t) ∧ Stable p s (enterCancel c.base t) := by
  have prep : Stable p s (prepared c.base 41 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 41 t).regs.get? .PC = some (sitePC c.base 41) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 41 + (2061820#21).signExtend 64 = cancelPC c.base := by
    change c.base + 164#64 + (2061820#21).signExtend 64 = c.base-35168
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 41 + (2061820#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.cancelEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 41 t) (sitePC c.base 41) (sequentialTarget c.base 41)
    (2061820#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCancel (b : Address) : sequentialTarget b 41 = b+168 := by
  change b + 164#64 + 4#64 = b + 168#64
  rw [BitVec.add_assoc]; rfl

theorem enterCancel_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCancel b s).regs.get? r = s.regs.get? r := by
  rw [enterCancel,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def resolvePC (b : Address) := b-1424
def enterResolve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 45 s) .nextPC (resolvePC base)) .x1
    (sequentialTarget base 45)) .PC (resolvePC base)

theorem transferResolve (e : Boundary c p s) (l : Live c p s t 45) :
    Edge c 45 t (enterResolve c.base t) ∧ Stable p s (enterResolve c.base t) := by
  have prep : Stable p s (prepared c.base 45 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 45 t).regs.get? .PC = some (sitePC c.base 45) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 45 + (2095548#21).signExtend 64 = resolvePC c.base := by
    change c.base + 180#64 + (2095548#21).signExtend 64 = c.base-1424
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 45 + (2095548#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.resolveEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 45 t) (sitePC c.base 45) (sequentialTarget c.base 45)
    (2095548#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkResolve (b : Address) : sequentialTarget b 45 = b+184 := by
  change b + 180#64 + 4#64 = b + 184#64
  rw [BitVec.add_assoc]; rfl

theorem enterResolve_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterResolve b s).regs.get? r = s.regs.get? r := by
  rw [enterResolve,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def createPC (b : Address) := b-32880
def enterCreate (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 61 s) .nextPC (createPC base)) .x1
    (sequentialTarget base 61)) .PC (createPC base)

theorem transferCreate (e : Boundary c p s) (l : Live c p s t 61) :
    Edge c 61 t (enterCreate c.base t) ∧ Stable p s (enterCreate c.base t) := by
  have prep : Stable p s (prepared c.base 61 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 61 t).regs.get? .PC = some (sitePC c.base 61) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 61 + (2064028#21).signExtend 64 = createPC c.base := by
    change c.base + 244#64 + (2064028#21).signExtend 64 = c.base-32880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 61 + (2064028#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.createEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 61 t) (sitePC c.base 61) (sequentialTarget c.base 61)
    (2064028#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkCreate (b : Address) : sequentialTarget b 61 = b+248 := by
  change b + 244#64 + 4#64 = b + 248#64
  rw [BitVec.add_assoc]; rfl

theorem enterCreate_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCreate b s).regs.get? r = s.regs.get? r := by
  rw [enterCreate,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def rejectPC (b : Address) := b-1632
def enterReject (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 71 s) .nextPC (rejectPC base)) .x1
    (sequentialTarget base 71)) .PC (rejectPC base)

theorem transferReject (e : Boundary c p s) (l : Live c p s t 71) :
    Edge c 71 t (enterReject c.base t) ∧ Stable p s (enterReject c.base t) := by
  have prep : Stable p s (prepared c.base 71 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 71 t).regs.get? .PC = some (sitePC c.base 71) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 71 + (2095236#21).signExtend 64 = rejectPC c.base := by
    change c.base + 284#64 + (2095236#21).signExtend 64 = c.base-1632
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 71 + (2095236#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.rejectEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 71 t) (sitePC c.base 71) (sequentialTarget c.base 71)
    (2095236#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReject (b : Address) : sequentialTarget b 71 = b+288 := by
  change b + 284#64 + 4#64 = b + 288#64
  rw [BitVec.add_assoc]; rfl

theorem enterReject_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReject b s).regs.get? r = s.regs.get? r := by
  rw [enterReject,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def bindPC (b : Address) := b-1184
def enterBind (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 75 s) .nextPC (bindPC base)) .x1
    (sequentialTarget base 75)) .PC (bindPC base)

theorem transferBind (e : Boundary c p s) (l : Live c p s t 75) :
    Edge c 75 t (enterBind c.base t) ∧ Stable p s (enterBind c.base t) := by
  have prep : Stable p s (prepared c.base 75 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 75 t).regs.get? .PC = some (sitePC c.base 75) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 75 + (2095668#21).signExtend 64 = bindPC c.base := by
    change c.base + 300#64 + (2095668#21).signExtend 64 = c.base-1184
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 75 + (2095668#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.bindEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 75 t) (sitePC c.base 75) (sequentialTarget c.base 75)
    (2095668#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkBind (b : Address) : sequentialTarget b 75 = b+304 := by
  change b + 300#64 + 4#64 = b + 304#64
  rw [BitVec.add_assoc]; rfl

theorem enterBind_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterBind b s).regs.get? r = s.regs.get? r := by
  rw [enterBind,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.QOpened.RISCV64
