import Requirements.ByteEqualityRISCV64Equal
import Proofs.ByteEqualityRISCV64Call

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (Word)

theorem foldZero {p : Placement} {s : Machine} {left right : Address}
    (start n : Nat) (diff : Word) :
    foldDifference p s left right start n diff = 0#64 ↔
      diff = 0#64 ∧ ∀ i < n, byteAt p s left (start + i) = byteAt p s right (start + i) := by
  induction n generalizing start diff with
  | zero => simp [foldDifference]
  | succ n ih =>
    rw [foldDifference, ih, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
    have byteEq : (byteAt p s left start).zeroExtend 64 = (byteAt p s right start).zeroExtend 64 ↔
        byteAt p s left start = byteAt p s right start := by
      constructor
      · intro h
        simpa [BitVec.zeroExtend] using congrArg (BitVec.setWidth 8) h
      · exact congrArg (BitVec.zeroExtend 64)
    rw [byteEq]
    constructor
    · rintro ⟨⟨zero, first⟩, tail⟩
      refine ⟨zero, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using first
      | succ i => simpa only [Nat.add_assoc, Nat.add_comm 1 i, Nat.succ_eq_add_one] using tail i (by omega)
    · rintro ⟨zero, all⟩
      refine ⟨⟨zero, by simpa using all 0 (by omega)⟩, ?_⟩
      intro i hi
      simpa only [Nat.add_assoc, Nat.add_comm i 1] using all (i + 1) (by omega)

theorem snapshot_get (p : Placement) (s : Machine) (base : Address) (n i : Nat) (h : i < n) :
    (snapshot p s base n)[i]'(by rw [snapshot_size]; exact h) =
      UInt8.ofBitVec (byteAt p s base i) := by
  change (Array.ofFn (fun k : Fin n => UInt8.ofBitVec (byteAt p s base k.val)))[i]'_ = _
  rw [Array.getElem_ofFn]

theorem outcome_good {p : Placement} {s : Machine} {left right : Address} {j : Descriptor}
    (good : j.toJob.Valid) :
    outcomeOf p s left right j = some (decide
      (foldDifference p s (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat 0 = 0#64)) := by
  let lhs := byteAt p s (left + j.leftOffset)
  let rhs := byteAt p s (right + j.rightOffset)
  have result : outcomeOf p s left right j = some (decide (prefixDifference lhs rhs j.count.toNat = 0#8)) := by
    unfold outcomeOf
    apply evaluate_valid _ _ _ _ _ good
    · intro i hi
      have offset : j.leftOffset.toNat + i < j.leftExtent.toNat := by
        have bound := good.1
        change j.leftOffset.toNat + j.count.toNat ≤ j.leftExtent.toNat at bound
        change i < j.count.toNat at hi
        omega
      erw [snapshot_get p s left _ _ offset]
      simp [lhs, byteAt, BitVec.ofNat_add, BitVec.add_assoc]
    · intro i hi
      have offset : j.rightOffset.toNat + i < j.rightExtent.toNat := by
        have bound := good.2
        change j.rightOffset.toNat + j.count.toNat ≤ j.rightExtent.toNat at bound
        change i < j.count.toNat at hi
        omega
      erw [snapshot_get p s right _ _ offset]
      simp [rhs, byteAt, BitVec.ofNat_add, BitVec.add_assoc]
  rw [result]
  congr 2
  apply propext
  rw [prefixDifference_zero_iff, foldZero]
  simp [lhs, rhs]

theorem outcome_bad {p : Placement} {s : Machine} {left right : Address} {j : Descriptor}
    (bad : ¬j.toJob.Valid) : outcomeOf p s left right j = none := by
  simp [outcomeOf, evaluate, bad]

end Libp2p.ByteEquality.RISCV64
