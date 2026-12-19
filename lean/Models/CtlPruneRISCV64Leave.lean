import Models.CtlPruneRISCV64Walk
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

abbrev LeaveTrace := MeshRemove.RISCV64.Events × MeshRemove.RISCV64.ChildEvents × MeshRemove.RISCV64.Events

structure LeaveRun (c : Call) (p : Mapping) (i : Nat) (t u : Machine) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.RISCV64.Boundary (c.leave i) p t
  ran : MeshRemove.RISCV64.Run (c.leave i) p t xs.1 xs.2.1 xs.2.2 u

def leaveCost (c : Call) (i : Nat) (xs : LeaveTrace) :=
  (MeshRemove.RISCV64.lead (c.leave i)).length + xs.1.length + xs.2.1.length +
    xs.2.2.length + (MeshRemove.RISCV64.tailTrace (c.leave i)).length

end Libp2p.CtlPrune.RISCV64
