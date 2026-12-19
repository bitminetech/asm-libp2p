import Models.CheckEventARM64Frame

namespace Libp2p.CheckEvent.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def ABI (_c : Call) (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .lr = s.readReg64 .lr ∧ t.readReg64 .x29 = s.readReg64 .x29 ∧
  ambient t = ambient s ∧
  ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)

end Libp2p.CheckEvent.ARM64
