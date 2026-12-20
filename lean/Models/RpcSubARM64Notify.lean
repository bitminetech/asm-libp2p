import Models.RpcSubARM64Sites

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)




def NotifyEnvironment (c : Call) (s : State) :=
  ∀ (f : Fields), PeerTopic.Valid (notification c.a.q f) → ∀ t : State, Same c s t.mem → t.status = .Running →
    NotifySite c t → PeerTopic.Inputs t.mem.read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f) →
    (∀ j < (notification c.a.q f).n, t.mem.read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) → PeerTopic.ARM64.CallBoundary c.notify t (notification c.a.q f)

structure NotifyRun (c : Call) (f : Fields) (t u : State) : Prop where
  entry : PeerTopic.ARM64.CallBoundary c.notify t (notification c.a.q f)
  site : NotifySite c t
  ran : PeerTopic.ARM64.Run c.notify t u (notification c.a.q f)

end Libp2p.RpcSub.ARM64
