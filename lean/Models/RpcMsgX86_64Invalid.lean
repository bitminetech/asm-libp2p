import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcMsgX86_64Sites

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

open Crypto.X86_64 (byteView)


def InvalidEnvironment (rights : Rights) (c : Call) (s : Cpu) :=
  ∀ (i : Nat), i < c.a.q.entries.length → ScoreInvalid.Valid (score c.a.q i) →
    ∀ t : Cpu, Same c s t.mem → t.ms = none → InvalidSite c t →
    t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32 →
    ScoreInvalid.Inputs (byteView t.mem).read64 c.a.state (c.frame+96) (score c.a.q i) → ScoreInvalid.X86_64.Boundary rights c.invalid t (score c.a.q i)

abbrev InvalidTrace := List Observation × List BehaviourPenalty.X86_64.Event

structure InvalidRun (rights : Rights) (c : Call) (i : Nat) (t u : Cpu) (es : InvalidTrace) : Prop where
  entry : ScoreInvalid.X86_64.Boundary rights c.invalid t (score c.a.q i)
  site : InvalidSite c t
  ran : ScoreInvalid.X86_64.Execution rights c.invalid t u (score c.a.q i)
  trace : es = ScoreInvalid.X86_64.events c.invalid t (score c.a.q i)

end Libp2p.RpcMsg.X86_64
