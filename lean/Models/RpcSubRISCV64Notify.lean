import Models.RpcSubRISCV64Sites
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def Call.event (c : Call) (f : Fields) : PeerTopic.RISCV64.Call :=
  ⟨c.notify,c.frame+176,c.a.actions,c.frame+48,c.frame,c.notifyRet,notification c.a.q f⟩


def NotifyEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ (f : Fields), PeerTopic.Valid (notification c.a.q f) → ∀ t : Machine, Stable p s t → Same c p s t →
    NotifySite c t → PeerTopic.Inputs (view p t).read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f) →
    (∀ j < (notification c.a.q f).n, (view p t).read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) → PeerTopic.RISCV64.Boundary (c.event f) p t

structure NotifyRun (c : Call) (p : Mapping) (f : Fields) (t u : Machine) : Prop where
  entry : PeerTopic.RISCV64.Boundary (c.event f) p t
  site : NotifySite c t
  ran : PeerTopic.RISCV64.Run (c.event f) t u

end Libp2p.RpcSub.RISCV64
