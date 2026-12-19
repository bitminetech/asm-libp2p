import Proofs.ConnTeardownRISCV64Recorded
import Proofs.ConnTeardownRISCV64Flow
noncomputable section
namespace Libp2p.ConnTeardown.RISCV64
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

def killPC (b : Address) := b-2784
def enterKill (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 88 s) .nextPC (killPC base)) .x1
    (sequentialTarget base 88)) .PC (killPC base)

theorem transferKill (e : Boundary c p s) (l : Live c p s t 88) :
    Edge c 88 t (enterKill c.base t) ∧ Stable p s (enterKill c.base t) := by
  have prep : Stable p s (prepared c.base 88 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 88 t).regs.get? .PC = some (sitePC c.base 88) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 88 + (2094016#21).signExtend 64 = killPC c.base := by
    change c.base + 352#64 + (2094016#21).signExtend 64 = c.base -2784
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 88 + (2094016#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-2784) (by decide)
    unfold killPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 88 t) (sitePC c.base 88) (sequentialTarget c.base 88)
    (2094016#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkKill (b : Address) : sequentialTarget b 88 = b+356 := by
  change b + 352#64 + 4#64 = b + 356#64
  rw [BitVec.add_assoc]; rfl

theorem enterKill_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterKill b s).regs.get? r = s.regs.get? r := by
  rw [enterKill,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def searchPC (b : Address) := b-60384
def enterSearch (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 112 s) .nextPC (searchPC base)) .x1
    (sequentialTarget base 112)) .PC (searchPC base)

theorem transferSearch (e : Boundary c p s) (l : Live c p s t 112) :
    Edge c 112 t (enterSearch c.base t) ∧ Stable p s (enterSearch c.base t) := by
  have prep : Stable p s (prepared c.base 112 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 112 t).regs.get? .PC = some (sitePC c.base 112) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 112 + (2036320#21).signExtend 64 = searchPC c.base := by
    change c.base + 448#64 + (2036320#21).signExtend 64 = c.base -60384
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 112 + (2036320#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-60384) (by decide)
    unfold searchPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 112 t) (sitePC c.base 112) (sequentialTarget c.base 112)
    (2036320#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkSearch (b : Address) : sequentialTarget b 112 = b+452 := by
  change b + 448#64 + 4#64 = b + 452#64
  rw [BitVec.add_assoc]; rfl

theorem enterSearch_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterSearch b s).regs.get? r = s.regs.get? r := by
  rw [enterSearch,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def restartPC (b : Address) := b-40928
def enterRestart (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 142 s) .nextPC (restartPC base)) .x1
    (sequentialTarget base 142)) .PC (restartPC base)

theorem transferRestart (e : Boundary c p s) (l : Live c p s t 142) :
    Edge c 142 t (enterRestart c.base t) ∧ Stable p s (enterRestart c.base t) := by
  have prep : Stable p s (prepared c.base 142 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 142 t).regs.get? .PC = some (sitePC c.base 142) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 142 + (2055656#21).signExtend 64 = restartPC c.base := by
    change c.base + 568#64 + (2055656#21).signExtend 64 = c.base -40928
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 142 + (2055656#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-40928) (by decide)
    unfold restartPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 142 t) (sitePC c.base 142) (sequentialTarget c.base 142)
    (2055656#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRestart (b : Address) : sequentialTarget b 142 = b+572 := by
  change b + 568#64 + 4#64 = b + 572#64
  rw [BitVec.add_assoc]; rfl

theorem enterRestart_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRestart b s).regs.get? r = s.regs.get? r := by
  rw [enterRestart,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def departPC (b : Address) := b-1760
def enterDepart (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 162 s) .nextPC (departPC base)) .x1
    (sequentialTarget base 162)) .PC (departPC base)

theorem transferDepart (e : Boundary c p s) (l : Live c p s t 162) :
    Edge c 162 t (enterDepart c.base t) ∧ Stable p s (enterDepart c.base t) := by
  have prep : Stable p s (prepared c.base 162 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 162 t).regs.get? .PC = some (sitePC c.base 162) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 162 + (2094744#21).signExtend 64 = departPC c.base := by
    change c.base + 648#64 + (2094744#21).signExtend 64 = c.base -1760
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 162 + (2094744#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-1760) (by decide)
    unfold departPC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 162 t) (sitePC c.base 162) (sequentialTarget c.base 162)
    (2094744#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkDepart (b : Address) : sequentialTarget b 162 = b+652 := by
  change b + 648#64 + 4#64 = b + 652#64
  rw [BitVec.add_assoc]; rfl

theorem enterDepart_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterDepart b s).regs.get? r = s.regs.get? r := by
  rw [enterDepart,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def reservePC (b : Address) := b-81680
def enterReserve (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 179 s) .nextPC (reservePC base)) .x1
    (sequentialTarget base 179)) .PC (reservePC base)

theorem transferReserve (e : Boundary c p s) (l : Live c p s t 179) :
    Edge c 179 t (enterReserve c.base t) ∧ Stable p s (enterReserve c.base t) := by
  have prep : Stable p s (prepared c.base 179 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 179 t).regs.get? .PC = some (sitePC c.base 179) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 179 + (2014756#21).signExtend 64 = reservePC c.base := by
    change c.base + 716#64 + (2014756#21).signExtend 64 = c.base -81680
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 179 + (2014756#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-81680) (by decide)
    unfold reservePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 179 t) (sitePC c.base 179) (sequentialTarget c.base 179)
    (2014756#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkReserve (b : Address) : sequentialTarget b 179 = b+720 := by
  change b + 716#64 + 4#64 = b + 720#64
  rw [BitVec.add_assoc]; rfl

theorem enterReserve_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterReserve b s).regs.get? r = s.regs.get? r := by
  rw [enterReserve,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def releasePC (b : Address) := b-82400
def enterRelease (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 200 s) .nextPC (releasePC base)) .x1
    (sequentialTarget base 200)) .PC (releasePC base)

theorem transferRelease (e : Boundary c p s) (l : Live c p s t 200) :
    Edge c 200 t (enterRelease c.base t) ∧ Stable p s (enterRelease c.base t) := by
  have prep : Stable p s (prepared c.base 200 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 200 t).regs.get? .PC = some (sitePC c.base 200) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 200 + (2013952#21).signExtend 64 = releasePC c.base := by
    change c.base + 800#64 + (2013952#21).signExtend 64 = c.base -82400
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 200 + (2013952#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even (2^64-82400) (by decide)
    unfold releasePC; rw [BitVec.sub_eq_add_neg]; exact z
  have ex := execute_call (prepared c.base 200 t) (sitePC c.base 200) (sequentialTarget c.base 200)
    (2013952#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkRelease (b : Address) : sequentialTarget b 200 = b+804 := by
  change b + 800#64 + 4#64 = b + 804#64
  rw [BitVec.add_assoc]; rfl

theorem enterRelease_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterRelease b s).regs.get? r = s.regs.get? r := by
  rw [enterRelease,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.ConnTeardown.RISCV64
