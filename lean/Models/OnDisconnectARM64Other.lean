import Models.OnDisconnectHistory
import Models.OnDisconnectARM64Sites

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure OtherEnvironment (c : Call) (s : State) (before : States c.a) (r : Round) : Prop where
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → OtherSite c t →
    before (project c.a t.mem) →
    t.mem.read64 (c.frame+64) = index c.a.q →
    t.mem.read64 (c.frame+72) = word (first c.a.q) → PeerOther.ARM64.CallBoundary c.other t c.a.extent c.a.q.connections (first c.a.q) r.entries

structure OtherRun (c : Call) (r : Round) (t u : State) : Prop where
  entry : PeerOther.ARM64.CallBoundary c.other t c.a.extent c.a.q.connections (first c.a.q) r.entries
  site : OtherSite c t
  key : t.mem.read64 (c.frame+64) = index c.a.q
  ran : PeerOther.ARM64.Run c.other t u (first c.a.q) c.a.q.connections r.entries
  bound : (PeerOther.ARM64.events c.other t (first c.a.q) c.a.q.connections r.entries).length ≤ 16 * r.entries.length + 22

end Libp2p.OnDisconnect.ARM64
