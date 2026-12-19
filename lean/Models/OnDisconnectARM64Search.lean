import Models.OnDisconnectHistory
import Models.OnDisconnectARM64Sites

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure TableInput (c : Call) (t : State) : Prop where
  handle : t.mem.read64 c.a.input = c.a.q.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    t.mem.read64 (c.a.state + word n) = c.a.q.headers n
  candidate : Slot.low32 c.a.q.handle < Slot.countWord (Peer.slotTable c.a.q.peers) →
    t.mem.read64 (c.a.state + Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle) =
      c.a.q.headers (Slot.offsetWord (Peer.slotTable c.a.q.peers) c.a.q.handle).toNat

def SearchEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → SearchSite c t →
    initial c.a s.mem (project c.a t.mem) →
    Peer.ARM64.Entry c.search t c.a.extent c.a.q.peers ∧ TableInput c t ∧
    ∀ x, MplexHeader.Span (Peer.ARM64.frame t) 80 x → c.nested x

structure SearchRun (c : Call) (t u : State) : Prop where
  entry : Peer.ARM64.Entry c.search t c.a.extent c.a.q.peers
  site : SearchSite c t
  input : TableInput c t
  ran : Peer.ARM64.Run c.search t c.a.q.peers u


end Libp2p.OnDisconnect.ARM64
