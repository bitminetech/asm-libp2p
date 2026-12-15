import Proofs.HeapAllocARM64Memory
namespace Libp2p.HeapAlloc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 44000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


variable {k j pos : Nat}


theorem incOrder (k : Nat) : word k + 1#64 = word (k+1) := (BitVec.ofNat_add ..).symm

theorem decOrder (k : Nat) : word (k+1) - 1#64 = word k := by
  rw [←incOrder,BitVec.add_sub_cancel]

theorem hiFalse (h : k ≤ q.top) (v : Valid q) :
    ((decide ((word q.capacity).toNat ≤ (word (2^k)).toNat)) &&
      !decide (word (2^k) = word q.capacity)) = false := by
  have := atCapacity v h
  simp [word] at this
  apply Bool.eq_iff_iff.mpr
  simp [←BitVec.toNat_inj]
  omega

end Libp2p.HeapAlloc.ARM64
