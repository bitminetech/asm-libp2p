import Proofs.PendFreeRISCV64Frame
import Proofs.PeerReleaseRISCV64State

noncomputable section
namespace Libp2p.PendFree.RISCV64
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


open MuxRst.RISCV64 (patchU32 patchU32_outside)

theorem flagStable (entry : Boundary c p s) (stable : Stable p s t) :
    Stable p s (patchU32 t (p.physical (c.record+4)) 0) := by
  unfold patchU32
  generalize indicesEq : List.range 4 = indices
  have valid : ∀ i ∈ indices, i < 4 := by rw [← indicesEq]; simp
  clear indicesEq
  induction indices generalizing t with
  | nil => exact stable
  | cons i rest ih =>
    apply ih
    · have inOutput := entry.ordinary _ (flagOwned entry i (valid i (by simp)))
      rw [entry.flagContiguous i (valid i (by simp))] at inOutput
      exact ⟨stable.registers, stable.tags, stable.effects, stable.cycles, stable.choices,
        stable.ordinary.trans (RAMFrame.insert inOutput _)⟩
    · intro j member
      exact valid j (by simp [member])


def flagged (c : Call) (p : Mapping) (t : Machine) :=
  put (patchU32 (prepared c.base 6 t) (p.physical (c.record+4)) 0) .PC (sequentialTarget c.base 6)

theorem flagStep (e : Boundary c p s) (l : Live c p s t 6)
    (ptr : t.regs.get? .x5 = some c.record) :
    Recorded c (event c.base 6 (some (c.record+4,4))) t (flagged c p t) ∧
    Live c p s (flagged c p t) 7 := by
  have prep : Stable p s (prepared c.base 6 t) := l.stable.put .nextPC _ rfl
  have target : (patchU32 (prepared c.base 6 t) (p.physical (c.record+4)) 0).regs.get? .nextPC =
      some (sequentialTarget c.base 6) := read_put _ _ _
  have dest := reg5 (prepared c.base 6 t) _ ((prepare_read (by decide)).trans ptr)
  have val : (rX_bits (.Regidx 0)).run (prepared c.base 6 t) = .ok 0#64 (prepared c.base 6 t) := rfl
  have align : (c.record+4#64).toNat % 4 = 0 := by
    have := dataAligned e
    bv_omega
  have grant := PeerRelease.RISCV64.vmem_write_U32 (.Regidx 5) ((0#64).setWidth 32)
    (e.flag _ prep) align dest
  have effect := PeerRelease.RISCV64.execute_store_U32 _ _ _ _ _ val grant
  refine ⟨Edge.recorded (l.step e effect target) ?_,(flagStable e prep).put .PC _ rfl,?_,?_⟩
  · change event c.base 6 ((t.regs.get? .x5).map (fun x => (x + 4#64,4))) = _
    rw [ptr]; rfl
  · intro i hi
    have fit : image.length ≤ executableExtent := by decide +kernel
    have apart (j : Nat) (hj : j < 4) :
        p.physical (c.base + BitVec.ofNat 64 i) ≠ p.physical (c.record+4) + BitVec.ofNat 64 j := by
      intro eq
      exact e.apart _ (flagOwned e j hj) _ (.inl (region_contains_offset _ e.textValid i (Nat.lt_of_lt_of_le hi fit)))
        (eq.trans (e.flagContiguous _ hj).symm)
    change ((patchU32 (prepared c.base 6 t) (p.physical (c.record+4)) 0).mem[
      (p.physical (c.base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
    rw [patchU32_outside _ _ _ _ apart]
    exact l.loaded i hi
  exact (read_put _ _ _).trans (congrArg some (pc_next _ 6 7 rfl))

theorem flagOther (c : Call) (p : Mapping) (t : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (flagged c p t).regs.get? r = t.regs.get? r := by
  rw [flagged,read_put_other _ _ _ _ pc]
  change (prepared c.base 6 t).regs.get? r = _
  exact prepare_read next

end Libp2p.PendFree.RISCV64
