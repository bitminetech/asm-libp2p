import Proofs.ConnOutRISCV64Recorded
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem transfer5 (e : Boundary c p s) (l : Live c p s t 5) :
    Edge c 5 t (enter c.base c.encoder 5 t) ∧ Stable p s (enter c.base c.encoder 5 t) := by
  have prep : Stable p s (prepared c.base 5 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 5 t).regs.get? .PC = some (sitePC c.base 5) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 5 + (-1188#21).signExtend 64 = c.encoder := by
    change c.base + 20#64 + (-1188#64) = c.base - 1168#64
    bv_omega
  have even : Sail.BitVec.access (sitePC c.base 5 + (-1188#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    change Sail.BitVec.access (c.base - 1168#64) 0 = _
    rw [BitVec.sub_eq_add_neg]
    exact VarintLength.RISCV64.aligned_offset _ e.even (2^64-1168) (by decide)
  have ex := execute_call (prepared c.base 5 t) (sitePC c.base 5) (sequentialTarget c.base 5)
    (-1188#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress5 (b : Address) : sequentialTarget b 5 = b+24 := by
  change b + 20#64 + 4#64 = b + 24#64
  rw [BitVec.add_assoc]; rfl

theorem transfer9 (e : Boundary c p s) (l : Live c p s t 9) :
    Edge c 9 t (enter c.base c.noise.base 9 t) ∧ Stable p s (enter c.base c.noise.base 9 t) := by
  have prep : Stable p s (prepared c.base 9 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 9 t).regs.get? .PC = some (sitePC c.base 9) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 9 + (-9684#21).signExtend 64 = c.noise.base := by
    change c.base + 36#64 + (-9684#64) = c.base - 9648#64
    bv_omega
  have even : Sail.BitVec.access (sitePC c.base 9 + (-9684#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    change Sail.BitVec.access (c.base - 9648#64) 0 = _
    rw [BitVec.sub_eq_add_neg]
    exact VarintLength.RISCV64.aligned_offset _ e.even (2^64-9648) (by decide)
  have ex := execute_call (prepared c.base 9 t) (sitePC c.base 9) (sequentialTarget c.base 9)
    (-9684#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress9 (b : Address) : sequentialTarget b 9 = b+40 := by
  change b + 36#64 + 4#64 = b + 40#64
  rw [BitVec.add_assoc]; rfl

theorem enter_other (b target : Address) (i : Fin 28) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enter b target i s).regs.get? r = s.regs.get? r := by
  rw [enter,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next



theorem frame16 (e : Boundary c p s) : c.frameBase.toNat % 16 = 0 := by
  have := e.stackAligned
  have := e.space
  simp [Call.frameBase,BitVec.toNat_sub]
  omega

theorem aligned (e : Boundary c p s) (i : Nat) (h : i%8 = 0) :
    (address c.frameBase i).toNat % 8 = 0 := aligned_offset _ i (frame_aligned e.stackAligned) h

end Libp2p.ConnOut.RISCV64
