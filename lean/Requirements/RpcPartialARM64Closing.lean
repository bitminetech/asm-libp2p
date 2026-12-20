import Models.ScoreMeshLeaveARM64Contract
import Models.RpcPartialARM64Entry

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def ABI (s t : State) :=
  t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
  t.readReg64 .lr = s.readReg64 .lr ∧ t.readReg64 .x29 = s.readReg64 .x29 ∧
  {ScoreMeshLeave.ARM64.retained t with sp := 0} =
    {ScoreMeshLeave.ARM64.retained s with sp := 0} ∧
  (∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
  (∀ j : BitVec 5, j ≠ 0 → j ≠ 1 → t.readVReg128 j = s.readVReg128 j)

def restoreEvents (c : Call) : List Observation :=
  [(c.base+812,[]),
   (c.base+816,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+820,[])]


def shortEvents (c : Call) : List Observation :=
  [(c.base+816,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+820,[])]


end Libp2p.RpcPartial.ARM64
