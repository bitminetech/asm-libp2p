import Models.OnDialFailedHistory
import Models.OnDialFailedARM64Sites

namespace Libp2p.OnDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


structure TableInput (c : Call) (t : State) : Prop where
  handle : t.mem.read64 c.a.input = c.a.q.lookup.handle
  header : ∀ n, n + 8 ≤ c.a.extent →
    t.mem.read64 (c.a.state + word n) = c.a.q.lookup.header n
  candidate : Slot.low32 c.a.q.lookup.handle < Slot.countWord (Conn.slotTable c.a.q.lookup.geometry) →
    t.mem.read64 (c.a.state + Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle) =
      c.a.q.lookup.header (Slot.offsetWord (Conn.slotTable c.a.q.lookup.geometry) c.a.q.lookup.handle).toNat

def SearchEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → SearchSite c t →
    initial c.a s.mem (project c.a t.mem) →
    Conn.ARM64.Entry c.search t c.a.extent c.a.q.lookup.geometry ∧ TableInput c t ∧
    ∀ x, MplexHeader.Span (Conn.ARM64.frame t) 48 x → c.nested x

structure SearchRun (c : Call) (t u : State) : Prop where
  entry : Conn.ARM64.Entry c.search t c.a.extent c.a.q.lookup.geometry
  site : SearchSite c t
  input : TableInput c t
  ran : Conn.ARM64.Run c.search t c.a.q.lookup.geometry u


end Libp2p.OnDialFailed.ARM64
