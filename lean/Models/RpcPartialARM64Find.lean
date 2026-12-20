import Models.RpcPartialARM64Sites

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def FindEnvironment (c : Call) (s : State) :=
  ∀ (f : Fields), TopicFind.Valid (query c.a.q f) → ∀ t : State, Same c s t.mem → t.status = .Running →
    FindSite c t → TopicFind.DataAt t.mem.read64 t.mem.read8 c.a.state (c.frame+192) (query c.a.q f) →
    TopicFind.ARM64.CallBoundary c.find t (query c.a.q f)

structure FindRun (c : Call) (f : Fields) (t u : State) : Prop where
  entry : TopicFind.ARM64.CallBoundary c.find t (query c.a.q f)
  site : FindSite c t
  ran : TopicFind.ARM64.Run c.find t u (query c.a.q f)

end Libp2p.RpcPartial.ARM64
