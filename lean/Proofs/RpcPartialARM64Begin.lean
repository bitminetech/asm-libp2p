import Models.ScoreMeshLeaveARM64Contract
import Proofs.RpcPartialGeometry
import Proofs.RpcPartialARM64View

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false


def retained (s : State) := { ScoreMeshLeave.ARM64.retained s with sp := 0 }

def kept (s t : State) :=
  retained t = retained s ∧
  (∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 29 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j)) ∧
  (∀ j : BitVec 5, j ≠ 0 → j ≠ 1 → t.readVReg128 j = s.readVReg128 j)

structure Slots (c : Call) (s : State) (m : Arm64.Memory) : Prop where
  fp : m.read64 (c.frame) = s.readReg64 .x29
  link : m.read64 (c.frame+8) = c.caller
  state : m.read64 (c.frame+16) = c.a.state
  input : m.read64 (c.frame+24) = c.a.input
  actions : m.read64 (c.frame+32) = c.a.actions
  output : m.read64 (c.frame+40) = c.a.retained

structure Held (c : Call) (s t : State) : Prop where
  live : t.status = .Running
  frame : Same c s t.mem
  keep : kept s t
  saved : Slots c s t.mem

structure At (c : Call) (s t : State) (ip : Word) : Prop extends Held c s t where
  ipAt : t.pc = ip
  stack : t.sp = c.frame


end Libp2p.RpcPartial.ARM64
