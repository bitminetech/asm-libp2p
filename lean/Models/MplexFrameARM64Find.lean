import Models.MplexFrameHistory
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def FindEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → FindSite c t →
    preparedState c.a s.mem (project c.a t.mem) →
    QueryData c.a c.frame t.mem → MuxFind.ARM64.CallBoundary c.find t (query c.a.q)

structure FindRun (c : Call) (t u : State) : Prop where
  entry : MuxFind.ARM64.CallBoundary c.find t (query c.a.q)
  site : FindSite c t
  input : QueryData c.a c.frame t.mem
  ran : MuxFind.ARM64.Run c.find t u (query c.a.q)
  bound : (MuxFind.ARM64.events c.find t (query c.a.q)).length ≤ 13 * c.a.q.chain.length + 12

end Libp2p.MplexFrame.ARM64
