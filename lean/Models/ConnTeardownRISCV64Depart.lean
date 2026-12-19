import Requirements.PeerDownRISCV64Equal
import Models.ConnTeardownRISCV64Lookup
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def Call.leave (c : Call) (q : PeerDown.Request) : PeerDown.RISCV64.Call :=
  ⟨c.depart,⟨c.a.state,c.frame+64,c.a.actions,q⟩,c.frame,c.departRet⟩

def downState (c : Call) (p : Mapping) (q : PeerDown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t d u, before (project c.a (view p t)) ∧ DepartSite c t ∧
    PeerDown.Inputs (c.leave q).a (view p t).read64 ∧
    PeerDown.RISCV64.Value p (c.leave q) t d u ∧ project c.a (view p u) = after

structure DepartEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) : Prop where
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
  entry : ∀ t : Machine, Stable p s t → Same c p s t → DepartSite c t → before (project c.a (view p t)) →
    PeerDown.Inputs (c.a.departure (c.frame+64)) (view p t).read64 →
    PeerDown.RISCV64.Boundary (c.leave c.a.q.down) p t ∧ ∀ x, (c.leave c.a.q.down).owned x → c.nested x ∨ c.a.writes x

structure DepartRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : PeerDown.RISCV64.Boundary (c.leave c.a.q.down) p t
  site : DepartSite c t
  run : ∃ xs plan d, PeerDown.RISCV64.Execution p (c.leave c.a.q.down) t xs plan d u ∧
    PeerDown.RISCV64.Nested p (c.leave c.a.q.down) plan d ∧ PeerDown.RISCV64.Bounded p (c.leave c.a.q.down) xs plan d

def leaveEvents (c : Call) :=
  departureEvents c ++ columnEvents c ++ downFieldsEvents c ++ peerFieldEvents c ++ departArgsEvents c ++ departCallEvents c

end Libp2p.ConnTeardown.RISCV64
