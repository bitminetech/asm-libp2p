import Proofs.FanoutMaintainARM64Resume

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


theorem listOffset (j : Nat) : word j <<< (2 : Nat) = word (4*j) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 4]
  simp only [word,BitVec.ofNat_mul]
  rfl

theorem lookup (a : Args) (i : Index) :
    a.column + i.setWidth 64 * word a.q.stride = a.flags i.toNat := by
  unfold Args.flags Candidates.entry
  change _ = a.column + word (a.q.stride * i.toNat)
  rw [Nat.mul_comm]
  simp only [word,BitVec.ofNat_mul,BitVec.ofNat_toNat]

theorem succWord (j : Nat) : word j + 1 = word (j+1) := by
  simp [word,BitVec.ofNat_add]

end Libp2p.FanoutMaintain.ARM64
