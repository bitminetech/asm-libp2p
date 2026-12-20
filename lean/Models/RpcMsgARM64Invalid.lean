import Models.RpcMsgARM64Sites

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def InvalidEnvironment (c : Call) (s : State) :=
  ∀ (i : Nat), i < c.a.q.entries.length → ScoreInvalid.Valid (score c.a.q i) →
    ∀ t : State, Same c s t.mem → t.status = .Running → InvalidSite c t →

    ScoreInvalid.Inputs t.mem.read64 c.a.state (c.frame+96) (score c.a.q i) → ScoreInvalid.ARM64.CallBoundary c.invalid t (score c.a.q i)

abbrev InvalidTrace := List Observation × List BehaviourPenalty.ARM64.Access

structure InvalidRun (c : Call) (i : Nat) (t u : State) (es : InvalidTrace) : Prop where
  entry : ScoreInvalid.ARM64.CallBoundary c.invalid t (score c.a.q i)
  site : InvalidSite c t
  ran : ScoreInvalid.ARM64.Execution c.invalid t u (score c.a.q i)
  trace : es = ScoreInvalid.ARM64.events c.invalid t (score c.a.q i)

end Libp2p.RpcMsg.ARM64
