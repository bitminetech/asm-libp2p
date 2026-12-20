import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcSubX86_64Sites

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)


def NotifyEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (f : Fields), PeerTopic.Valid (notification c.a.q f) → ∀ t : Cpu, Same c s t.mem → t.ms = none →
    NotifySite c t → PeerTopic.Inputs (byteView t.mem).read64 c.a.actions (c.frame+176) (c.frame+48) (notification c.a.q f) →
    (∀ j < (notification c.a.q f).n, (byteView t.mem).read8 (c.frame+208+word j) =
      (notification c.a.q f).payload j) → PeerTopic.X86_64.Boundary rights c.notify t (notification c.a.q f)

structure NotifyRun (rights : Rights) (c : Call) (f : Fields) (t u : Cpu) : Prop where
  entry : PeerTopic.X86_64.Boundary rights c.notify t (notification c.a.q f)
  site : NotifySite c t
  ran : PeerTopic.X86_64.Run rights c.notify t u (notification c.a.q f)

end Libp2p.RpcSub.X86_64
