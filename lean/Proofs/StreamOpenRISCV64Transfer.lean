import Proofs.StreamOpenRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


def allocPC (b : Address) := b-52336
def enterAlloc (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 24 s) .nextPC (allocPC base)) .x1
    (sequentialTarget base 24)) .PC (allocPC base)

theorem transferAlloc (e : Boundary c p s) (l : Live c p s t 24) :
    Edge c 24 t (enterAlloc c.base t) ∧ Stable p s (enterAlloc c.base t) := by
  have prep : Stable p s (prepared c.base 24 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 24 t).regs.get? .PC = some (sitePC c.base 24) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 24 + (2044720#21).signExtend 64 = allocPC c.base := by
    change c.base + 96#64 + (2044720#21).signExtend 64 = c.base-52336
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 24 + (2044720#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.allocEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 24 t) (sitePC c.base 24) (sequentialTarget c.base 24)
    (2044720#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAlloc (b : Address) : sequentialTarget b 24 = b+100 := by
  change b + 96#64 + 4#64 = b + 100#64
  rw [BitVec.add_assoc]; rfl

theorem enterAlloc_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAlloc b s).regs.get? r = s.regs.get? r := by
  rw [enterAlloc,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def greetPC (b : Address) := b-55712
def enterGreet (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 46 s) .nextPC (greetPC base)) .x1
    (sequentialTarget base 46)) .PC (greetPC base)

theorem transferGreet (e : Boundary c p s) (l : Live c p s t 46) :
    Edge c 46 t (enterGreet c.base t) ∧ Stable p s (enterGreet c.base t) := by
  have prep : Stable p s (prepared c.base 46 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 46 t).regs.get? .PC = some (sitePC c.base 46) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 46 + (2041256#21).signExtend 64 = greetPC c.base := by
    change c.base + 184#64 + (2041256#21).signExtend 64 = c.base-55712
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 46 + (2041256#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.greetEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 46 t) (sitePC c.base 46) (sequentialTarget c.base 46)
    (2041256#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkGreet (b : Address) : sequentialTarget b 46 = b+188 := by
  change b + 184#64 + 4#64 = b + 188#64
  rw [BitVec.add_assoc]; rfl

theorem enterGreet_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterGreet b s).regs.get? r = s.regs.get? r := by
  rw [enterGreet,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def offerPC (b : Address) := b-55984
def enterOffer (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 50 s) .nextPC (offerPC base)) .x1
    (sequentialTarget base 50)) .PC (offerPC base)

theorem transferOffer (e : Boundary c p s) (l : Live c p s t 50) :
    Edge c 50 t (enterOffer c.base t) ∧ Stable p s (enterOffer c.base t) := by
  have prep : Stable p s (prepared c.base 50 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 50 t).regs.get? .PC = some (sitePC c.base 50) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 50 + (2040968#21).signExtend 64 = offerPC c.base := by
    change c.base + 200#64 + (2040968#21).signExtend 64 = c.base-55984
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 50 + (2040968#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.offerEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 50 t) (sitePC c.base 50) (sequentialTarget c.base 50)
    (2040968#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkOffer (b : Address) : sequentialTarget b 50 = b+204 := by
  change b + 200#64 + 4#64 = b + 204#64
  rw [BitVec.add_assoc]; rfl

theorem enterOffer_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterOffer b s).regs.get? r = s.regs.get? r := by
  rw [enterOffer,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def disposePC (b : Address) := b-880
def enterDispose (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 99 s) .nextPC (disposePC base)) .x1
    (sequentialTarget base 99)) .PC (disposePC base)

theorem transferDispose (e : Boundary c p s) (l : Live c p s t 99) :
    Edge c 99 t (enterDispose c.base t) ∧ Stable p s (enterDispose c.base t) := by
  have prep : Stable p s (prepared c.base 99 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 99 t).regs.get? .PC = some (sitePC c.base 99) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 99 + (2095876#21).signExtend 64 = disposePC c.base := by
    change c.base + 396#64 + (2095876#21).signExtend 64 = c.base-880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 99 + (2095876#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.disposeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 99 t) (sitePC c.base 99) (sequentialTarget c.base 99)
    (2095876#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDispose (b : Address) : sequentialTarget b 99 = b+400 := by
  change b + 396#64 + 4#64 = b + 400#64
  rw [BitVec.add_assoc]; rfl

theorem enterDispose_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDispose b s).regs.get? r = s.regs.get? r := by
  rw [enterDispose,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def dropPC (b : Address) := b-80192
def enterDrop (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 104 s) .nextPC (dropPC base)) .x1
    (sequentialTarget base 104)) .PC (dropPC base)

theorem transferDrop (e : Boundary c p s) (l : Live c p s t 104) :
    Edge c 104 t (enterDrop c.base t) ∧ Stable p s (enterDrop c.base t) := by
  have prep : Stable p s (prepared c.base 104 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 104 t).regs.get? .PC = some (sitePC c.base 104) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 104 + (2016544#21).signExtend 64 = dropPC c.base := by
    change c.base + 416#64 + (2016544#21).signExtend 64 = c.base-80192
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 104 + (2016544#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.dropEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 104 t) (sitePC c.base 104) (sequentialTarget c.base 104)
    (2016544#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDrop (b : Address) : sequentialTarget b 104 = b+420 := by
  change b + 416#64 + 4#64 = b + 420#64
  rw [BitVec.add_assoc]; rfl

theorem enterDrop_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDrop b s).regs.get? r = s.regs.get? r := by
  rw [enterDrop,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

end Libp2p.StreamOpen.RISCV64
