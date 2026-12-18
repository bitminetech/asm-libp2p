import Proofs.AllocSlotARM64Clear
import Proofs.HeapFreeARM64Memory
import Proofs.MplexEmitARM64Carry
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open StreamReset.ARM64 (widen thenWrite)
open VarintLength.ARM64 (ambient)

variable {b : Word} {s t u : State} {q : Request} {initial : Cursor}
  {m n : Memory} {rs : List Record} {z : Spot} {P : Word → Prop}

open VarintLength.ARM64 (compareFlags compare_carry)
theorem belowEq (a b : Word) :
    (!( (compareFlags a b).c && !(compareFlags a b).z)) = decide (a ≤ b) := by
  rw [compare_carry,AllocSlot.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.le_def,BitVec.eq_of_toNat_eq]
  all_goals bv_omega

def least (a b : Word) := if a ≤ b then a else b

theorem select (a b : Word) :
    (if !(compareFlags a b).c then a else b) = least a b := by
  rw [compare_carry]
  simp [least,BitVec.le_def]
  split <;> split <;> bv_omega

theorem leFlag (a b : Word) :
    ((compareFlags a b).c = false ∨ a = b) ↔ a ≤ b := by
  rw [compare_carry]
  simp only [decide_eq_false_iff_not,BitVec.le_def]
  bv_omega

theorem ltFlag (a b : Word) :
    ((compareFlags a b).c = true ∧ ¬a = b) ↔ ¬a ≤ b := by
  rw [compare_carry]
  simp only [decide_eq_true_eq,BitVec.le_def]
  bv_omega

theorem emptyHead (x : Word) :
    (AddWithCarry64 x 1#64 false).2.z = decide (x = 18446744073709551615#64) :=
  HeapFree.ARM64.nilFlag x

end Libp2p.MplexEmit.ARM64
