import Proofs.GossipPeerUpRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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


def lookupPC (b : Address) := b-2880
def enterLookup (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 15 s) .nextPC (lookupPC base)) .x1
    (sequentialTarget base 15)) .PC (lookupPC base)

theorem transferLookup (e : Boundary c p s) (l : Live c p s t 15) :
    Edge c 15 t (enterLookup c.base t) ∧ Stable p s (enterLookup c.base t) := by
  have prep : Stable p s (prepared c.base 15 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 15 t).regs.get? .PC = some (sitePC c.base 15) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 15 + (2094212#21).signExtend 64 = lookupPC c.base := by
    change c.base + 60#64 + (2094212#21).signExtend 64 = c.base-2880
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 15 + (2094212#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.lookupEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 15 t) (sitePC c.base 15) (sequentialTarget c.base 15)
    (2094212#21) current (read_put _ _ _) even (e.profile _ prep).1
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

def wipePC (b : Address) := b-42016
def enterWipe (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 27 s) .nextPC (wipePC base)) .x1
    (sequentialTarget base 27)) .PC (wipePC base)

theorem transferWipe (e : Boundary c p s) (l : Live c p s t 27) :
    Edge c 27 t (enterWipe c.base t) ∧ Stable p s (enterWipe c.base t) := by
  have prep : Stable p s (prepared c.base 27 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 27 t).regs.get? .PC = some (sitePC c.base 27) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 27 + (2055028#21).signExtend 64 = wipePC c.base := by
    change c.base + 108#64 + (2055028#21).signExtend 64 = c.base-42016
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 27 + (2055028#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.wipeEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 27 t) (sitePC c.base 27) (sequentialTarget c.base 27)
    (2055028#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkWipe (b : Address) : sequentialTarget b 27 = b+112 := by
  change b + 108#64 + 4#64 = b + 112#64
  rw [BitVec.add_assoc]; rfl

theorem enterWipe_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterWipe b s).regs.get? r = s.regs.get? r := by
  rw [enterWipe,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def attemptPC (b : Address) := b+38720
def enterAttempt (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 50 s) .nextPC (attemptPC base)) .x1
    (sequentialTarget base 50)) .PC (attemptPC base)

theorem transferAttempt (e : Boundary c p s) (l : Live c p s t 50) :
    Edge c 50 t (enterAttempt c.base t) ∧ Stable p s (enterAttempt c.base t) := by
  have prep : Stable p s (prepared c.base 50 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 50 t).regs.get? .PC = some (sitePC c.base 50) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 50 + (38520#21).signExtend 64 = attemptPC c.base := by
    change c.base + 200#64 + (38520#21).signExtend 64 = c.base+38720
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 50 + (38520#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.attemptEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 50 t) (sitePC c.base 50) (sequentialTarget c.base 50)
    (38520#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAttempt (b : Address) : sequentialTarget b 50 = b+204 := by
  change b + 200#64 + 4#64 = b + 204#64
  rw [BitVec.add_assoc]; rfl

theorem enterAttempt_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAttempt b s).regs.get? r = s.regs.get? r := by
  rw [enterAttempt,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def resolvePC (b : Address) := b-18352
def enterResolve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 56 s) .nextPC (resolvePC base)) .x1
    (sequentialTarget base 56)) .PC (resolvePC base)

theorem transferResolve (e : Boundary c p s) (l : Live c p s t 56) :
    Edge c 56 t (enterResolve c.base t) ∧ Stable p s (enterResolve c.base t) := by
  have prep : Stable p s (prepared c.base 56 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 56 t).regs.get? .PC = some (sitePC c.base 56) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 56 + (2078576#21).signExtend 64 = resolvePC c.base := by
    change c.base + 224#64 + (2078576#21).signExtend 64 = c.base-18352
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 56 + (2078576#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.resolveEven 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 56 t) (sitePC c.base 56) (sequentialTarget c.base 56)
    (2078576#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkResolve (b : Address) : sequentialTarget b 56 = b+228 := by
  change b + 224#64 + 4#64 = b + 228#64
  rw [BitVec.add_assoc]; rfl

theorem enterResolve_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterResolve b s).regs.get? r = s.regs.get? r := by
  rw [enterResolve,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.GossipPeerUp.RISCV64
