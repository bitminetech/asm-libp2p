import Proofs.QEvDropRISCV64Invoke

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}


open Copy.RISCV64 (memoryView)

theorem countBytes (e : Entry c p s) (h : Ready c p s t) {a : Nat} (small : a < 2^64)
    (outside : ¬c.frame.Contains (BitVec.ofNat 64 a)) :
    memoryView p t a = writeCount (memoryView p s) c.events.toNat
      (byteCount (remaining c.records c.accepted)) a := by
  have bound := e.valid.1
  have total := count_conservation c.records c.accepted
  have fits : byteCount (remaining c.records c.accepted) < 2^64 := by
    unfold capacity at bound
    omega
  have count : (c.queue 16).toNat = c.events.toNat + 16 := by
    have := e.stateFits
    unfold partOffset capacity at this
    rw [Call.queue,BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change c.events.toNat + 16 < 2^64; omega)
  simp only [memoryView, if_pos small, writeCount]
  split <;> rename_i hit
  · let i := a - (c.events.toNat + 16)
    have hi : i < 8 := by unfold i; omega
    have point : BitVec.ofNat 64 a = c.queue 16 + BitVec.ofNat 64 i := by
      have eq : a = (c.queue 16).toNat + i := by unfold i; omega
      exact (congrArg (BitVec.ofNat 64) eq).trans (by simp [BitVec.ofNat_add])
    have plain (v : Address) : extend_value false v = v := by
      unfold extend_value sign_extend Sail.BitVec.signExtend
      bv_decide
    rw [point, ← Copy.RISCV64.wordLane _ _ ⟨i,hi⟩, h.saved.count, plain]
    apply UInt8.toNat.inj
    change ((BitVec.ofNat 64 (byteCount (remaining c.records c.accepted)) >>> (8 * i)).setWidth 8).toNat = _
    simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fits, i]
  · apply congrArg UInt8.ofBitVec
    apply h.saved.rest _ outside
    rintro ⟨lo,hi⟩
    change (c.queue 16).toNat ≤ (BitVec.ofNat 64 a).toNat at lo
    change (BitVec.ofNat 64 a).toNat < (c.queue 16).toNat + 8 at hi
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at lo hi
    omega

theorem copyResult (e : Entry c p s) (h : Ready c p s t)
    (mem : memoryView p u = (Copy.runJob (memoryView p t)
        (copyJob c.records c.accepted) (c.slot 48).toNat c.events.toNat).2)
    (status : u.regs.get? .x10 = some 0) : referenceMatch c p s u := by
  refine ⟨status, ?_⟩
  intro a small outside
  have expected := congrArg (fun pair : Nat × Copy.Memory => pair.2 a)
    (copy_effect (memoryView p s) c.records c.accepted (c.slot 48).toNat c.events.toNat e.valid)
  unfold Copy.runJob at expected
  rw [resolve_copy _ _ _ _ e.valid] at expected
  rw [mem, Copy.runJob, resolve_copy _ _ _ _ e.valid]
  dsimp only at expected ⊢
  rw [← expected]
  unfold Copy.reference
  split <;> rename_i inside
  · let x := c.events.toNat + (partOffset + removed c.records c.accepted) +
      (a - (c.events.toNat + partOffset))
    have valid := e.valid.1
    have sums := count_conservation c.records c.accepted
    have within : Copy.Within c.events.toNat (partOffset + capacity) x := by
      obtain ⟨lo, hi⟩ := inside
      dsimp [x]
      exact ⟨by omega, by omega⟩
    have fits : x < 2^64 := Nat.lt_of_lt_of_le within.2 e.stateValid
    apply countBytes e h fits
    intro hf
    apply e.frameState _ hf (BitVec.ofNat 64 x) _ rfl
    change Copy.Within c.events.toNat (partOffset + capacity) (BitVec.ofNat 64 x).toNat
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    exact within
  · exact countBytes e h small outside

end Libp2p.QEvDrop.RISCV64
