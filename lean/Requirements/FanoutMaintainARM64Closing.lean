import Models.FanoutMaintainARM64Permute

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def ABI (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .lr = s.readReg64 .lr ∧ t.readReg64 .x29 = s.readReg64 .x29 ∧
  Crypto.ARM64.Imported.returnStable t = Crypto.ARM64.Imported.returnStable s ∧
  ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

end Libp2p.FanoutMaintain.ARM64
