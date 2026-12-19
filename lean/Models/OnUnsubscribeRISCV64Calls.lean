import Models.OnUnsubscribeRISCV64Environment
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

abbrev PruneTrace := List Observation

structure PruneRun (c : Call) (p : Mapping) (j : Nat) (t u : Machine) (xs : PruneTrace) : Prop where
  entry : PruneTo.RISCV64.Boundary (c.pruneCall j) p t
  site : PruneSite c t
  ran : PruneTo.RISCV64.Run (c.pruneCall j) p t u
  events : xs = PruneTo.RISCV64.events (c.pruneCall j)

abbrev LeaveTrace := MeshRemove.RISCV64.Events × MeshRemove.RISCV64.ChildEvents × MeshRemove.RISCV64.Events

structure LeaveRun (c : Call) (p : Mapping) (i j : Nat) (t u : Machine) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.RISCV64.Boundary (c.leave i j) p t
  site : RemoveSite c i j t
  ran : MeshRemove.RISCV64.Run (c.leave i j) p t xs.1 xs.2.1 xs.2.2 u

abbrev AnnounceTrace := List Observation

structure AnnounceRun (c : Call) (p : Mapping) (_i : Nat) (t u : Machine) (xs : AnnounceTrace) : Prop where
  entry : GSAnnounce.RISCV64.Boundary (c.broadcast) p t
  site : AnnounceSite c t
  ran : GSAnnounce.RISCV64.Run (c.broadcast) p t u
  events : xs = GSAnnounce.RISCV64.events (c.broadcast)

def leaveCost (c : Call) (i j : Nat) (xs : LeaveTrace) :=
  (MeshRemove.RISCV64.lead (c.leave i j)).length + xs.1.length + xs.2.1.length +
    xs.2.2.length + (MeshRemove.RISCV64.tailTrace (c.leave i j)).length


end Libp2p.OnUnsubscribe.RISCV64
