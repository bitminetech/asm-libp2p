import Models.RpcSubRISCV64Sites
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM





def Call.leave (c : Call) (i : Nat) : MeshRemove.RISCV64.Call :=
  ⟨c.remove,c.a.sub i,c.a.topic i,c.a.now,c.a.state+920,c.frame,c.removeRet,c.a.q.membership i⟩

def RemoveEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (i : Nat), i < c.a.q.entries.length → MeshRemove.valid (c.a.q.membership i) →
    ∀ t : Machine, Stable p s t → Same c p s t → RemoveSite c (c.a.sub i) (c.a.topic i) t →

    MeshRemove.Inputs (view p t).read64 (c.a.sub i) (c.a.topic i) c.a.now (c.a.state+920)
      (c.a.q.membership i) → MeshRemove.RISCV64.Boundary (c.leave i) p t

abbrev LeaveTrace := MeshRemove.RISCV64.Events × MeshRemove.RISCV64.ChildEvents × MeshRemove.RISCV64.Events

structure LeaveRun (c : Call) (p : Mapping) (i : Nat) (t u : Machine) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.RISCV64.Boundary (c.leave i) p t
  ran : MeshRemove.RISCV64.Run (c.leave i) p t xs.1 xs.2.1 xs.2.2 u

def leaveCost (c : Call) (i : Nat) (xs : LeaveTrace) :=
  (MeshRemove.RISCV64.lead (c.leave i)).length + xs.1.length + xs.2.1.length +
    xs.2.2.length + (MeshRemove.RISCV64.tailTrace (c.leave i)).length

end Libp2p.RpcSub.RISCV64
