import Models.OnUnsubscribeARM64Environment

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

abbrev PruneTrace := List (Observation ⊕ BackoffSecs.ARM64.Access)

structure PruneRun (c : Call) (j : Nat) (t u : State) (xs : PruneTrace) : Prop where
  entry : PruneTo.ARM64.CallBoundary c.prune t (c.a.q.row j).prune
  site : PruneSite c t
  ran : PruneTo.ARM64.Run c.prune t u (c.a.q.row j).prune
  events : xs = PruneTo.ARM64.events c.prune t (c.a.q.row j).prune

abbrev LeaveTrace := List Observation

structure LeaveRun (c : Call) (i j : Nat) (t u : State) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.row j).leave
  site : RemoveSite c i j t
  ran : MeshRemove.ARM64.Execution c.remove t u (c.a.q.row j).leave
  events : xs = MeshRemove.ARM64.events c.remove t (c.a.q.row j).leave

abbrev AnnounceTrace := List Observation

structure AnnounceRun (c : Call) (_i : Nat) (t u : State) (xs : AnnounceTrace) : Prop where
  entry : GSAnnounce.ARM64.CallBoundary c.announce t c.a.q.announce
  site : AnnounceSite c t
  ran : GSAnnounce.ARM64.Run c.announce t u c.a.q.announce
  events : xs = GSAnnounce.ARM64.events c.announce t c.a.q.announce

def leaveCost (_c : Call) (_i _j : Nat) (xs : LeaveTrace) := xs.length


end Libp2p.OnUnsubscribe.ARM64
