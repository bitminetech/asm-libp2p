import Models.QClosedHistory
import Models.QClosedARM64Sites

namespace Libp2p.QClosed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def SearchEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → SearchSite c t →
    initial c.a s.mem (project c.a t.mem) →
    QConnOf.ARM64.Entry c.search t c.a.q.lookup

structure SearchRun (c : Call) (t u : State) : Prop where
  entry : QConnOf.ARM64.Entry c.search t c.a.q.lookup
  site : SearchSite c t
  ran : QConnOf.ARM64.Run c.search t c.a.q.lookup u


end Libp2p.QClosed.ARM64
