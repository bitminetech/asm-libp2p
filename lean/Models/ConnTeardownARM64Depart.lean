import Requirements.PeerDownARM64Equal
import Models.ConnTeardownARM64Lookup

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def Call.leave (c : Call) (q : PeerDown.Request) : PeerDown.ARM64.Call :=
  ⟨c.depart,⟨c.a.state,c.frame+64,c.a.actions,q⟩,c.frame,c.departRet⟩

def downState (c : Call) (q : PeerDown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t d u, before (project c.a t.mem) ∧ DepartSite c t ∧
    PeerDown.Inputs (c.leave q).a t.mem.read64 ∧
    PeerDown.ARM64.Value (c.leave q) t d u ∧ project c.a u.mem = after

structure DepartEnvironment (c : Call) (s : State) (before : States c.a) : Prop where
  count : ∀ m, before (project c.a m) → m.read64 (c.a.state+1352) = word c.a.q.down.departure.rows.length
  row : ∀ m, before (project c.a m) →
    ((word c.a.q.down.departure.rows.length * c.a.q.peer) <<< 6) + m.read64 (c.a.state+1360) =
      word c.a.q.down.departure.cellOffset
  topics : ∀ m, before (project c.a m) → m.read64 (c.a.state+1344) = word c.a.q.down.departure.topicOffset
  fields : ∀ m, before (project c.a m) →
    let a := c.a.departure (c.frame+64)
    m.read64 a.child.scoring = a.q.departure.scoring ∧
    m.read64 (a.state+1440) = word a.q.departure.promiseOffset ∧
    (∀ j (_hj : j < PromiseDropPeer.capacity), a.q.departure.promises[j]? =
      some (m.read64 (PromiseDropPeer.record a.child.table j))) ∧
    GossipPeerDown.Pending a.child m.read64 a.child.cell a.child.topic a.q.departure.rows ∧
    m.read64 (a.state+984) = a.q.retention ∧ m.read64 a.peer = (1#32 ++ a.q.generation) ∧
    m.read64 (a.peer+16) = word a.q.id.length ∧ PeerDown.ListHeader a m.read64
  entry : ∀ t : State, Same c s t.mem → t.status = .Running → DepartSite c t → before (project c.a t.mem) →
    PeerDown.Inputs (c.a.departure (c.frame+64)) t.mem.read64 →
    PeerDown.ARM64.Boundary (c.leave c.a.q.down) t ∧ ∀ x, (c.leave c.a.q.down).owned x → c.nested x ∨ c.a.writes x

structure DepartRun (c : Call) (t u : State) : Prop where
  entry : PeerDown.ARM64.Boundary (c.leave c.a.q.down) t
  site : DepartSite c t
  run : ∃ xs plan d, PeerDown.ARM64.Execution (c.leave c.a.q.down) t xs plan d u ∧
    PeerDown.ARM64.Nested (c.leave c.a.q.down) plan d ∧ PeerDown.ARM64.Bounded (c.leave c.a.q.down) xs plan d

def leaveEvents (c : Call) :=
  departureEvents c ++ columnEvents c ++ downFieldsEvents c ++ peerFieldEvents c ++ departArgsEvents c ++ departCallEvents c

end Libp2p.ConnTeardown.ARM64
