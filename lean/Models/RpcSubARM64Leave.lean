import Models.RpcSubARM64Sites

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)




def RemoveEnvironment (c : Call) (s : State) :=
  ∀ (i : Nat), i < c.a.q.entries.length → MeshRemove.valid (c.a.q.membership i) →
    ∀ t : State, Same c s t.mem → t.status = .Running → RemoveSite c (c.a.sub i) (c.a.topic i) t →

    MeshRemove.Inputs t.mem.read64 (c.a.sub i) (c.a.topic i) c.a.now (c.a.state+920)
      (c.a.q.membership i) → MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.membership i)

abbrev LeaveTrace := List Observation

structure LeaveRun (c : Call) (i : Nat) (t u : State) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.membership i)
  ran : MeshRemove.ARM64.Execution c.remove t u (c.a.q.membership i)
  events : xs = MeshRemove.ARM64.events c.remove t (c.a.q.membership i)
  site : RemoveSite c (c.a.sub i) (c.a.topic i) t

def leaveCost (_c : Call) (_i : Nat) (xs : LeaveTrace) := xs.length

end Libp2p.RpcSub.ARM64
