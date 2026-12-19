import Models.OnUnsubscribeX86_64Environment

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

abbrev PruneTrace := List (Observation ⊕ BackoffSecs.X86_64.Event)

structure PruneRun (rights : Rights) (c : Call) (j : Nat) (t u : Cpu) (xs : PruneTrace) : Prop where
  entry : PruneTo.X86_64.Boundary rights c.prune t (c.a.q.row j).prune
  site : PruneSite c t
  ran : PruneTo.X86_64.Run rights c.prune t u (c.a.q.row j).prune
  events : xs = PruneTo.X86_64.events c.prune t (c.a.q.row j).prune

abbrev LeaveTrace := List Observation

structure LeaveRun (rights : Rights) (c : Call) (i j : Nat) (t u : Cpu) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.row j).leave
  site : RemoveSite c i j t
  ran : MeshRemove.X86_64.Execution rights c.remove t u (c.a.q.row j).leave
  events : xs = MeshRemove.X86_64.events c.remove t (c.a.q.row j).leave

abbrev AnnounceTrace := List Observation

structure AnnounceRun (rights : Rights) (c : Call) (_i : Nat) (t u : Cpu) (xs : AnnounceTrace) : Prop where
  entry : GSAnnounce.X86_64.Boundary rights c.announce t c.a.q.announce
  site : AnnounceSite c t
  ran : GSAnnounce.X86_64.Run rights c.announce t u c.a.q.announce
  events : xs = GSAnnounce.X86_64.events c.announce t c.a.q.announce

def leaveCost (_c : Call) (_i _j : Nat) (xs : LeaveTrace) := xs.length


end Libp2p.OnUnsubscribe.X86_64
