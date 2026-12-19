import Models.ConnTeardownHistory
import Models.ConnTeardownARM64Sites

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def detached (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+16) (-1)

structure PeerEnvironment (c : Call) (s : State) (before : States c.a) : Prop where
  peer : ∀ m, before (project c.a m) → m.read64 (c.a.connection+16) = c.a.q.peer
  flags : c.a.q.peer = -1 → ∀ m, before (project c.a m) → m.read64 (c.a.connection+8) = c.a.q.flags
  primaryData : c.a.q.peer ≠ -1 → ∀ m, detached c before (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.q.peers ∧ m.read64 (c.a.peer+8) = c.a.q.primary ∧
    m.read64 (c.a.state+1296) = word c.a.q.connections
  entry : primary c.a.q → ∀ t : State, Same c s t.mem → t.status = .Running → SearchSite c t →
    detached c before (project c.a t.mem) →
    t.mem.read64 (c.frame+64) = c.a.q.peer →
    t.mem.read64 (c.frame+72) = word (conn c.a.q) → PeerOther.ARM64.CallBoundary c.search t c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries

structure SearchRun (c : Call) (t u : State) : Prop where
  entry : PeerOther.ARM64.CallBoundary c.search t c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries
  site : SearchSite c t
  key : t.mem.read64 (c.frame+64) = c.a.q.peer
  ran : PeerOther.ARM64.Run c.search t u (conn c.a.q) c.a.q.connections c.a.q.entries
  bound : (PeerOther.ARM64.events c.search t (conn c.a.q) c.a.q.connections c.a.q.entries).length ≤ 16 * c.a.q.entries.length + 22

end Libp2p.ConnTeardown.ARM64
