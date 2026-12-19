import Requirements.PeerDownX86_64Equal
import Models.ConnTeardownX86_64Lookup
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def Call.leave (c : Call) (q : PeerDown.Request) : PeerDown.X86_64.Call :=
  ⟨c.depart,⟨c.a.state,c.frame+64,c.a.actions,q⟩,c.frame-8,c.departRet⟩

def downState (c : Call) (q : PeerDown.Request) (before : States c.a) : States c.a :=
  fun after => ∃ t d u, before (project c.a (byteView t.mem)) ∧ DepartSite c t ∧
    PeerDown.Inputs (c.leave q).a (byteView t.mem).read64 ∧
    PeerDown.X86_64.Value (c.leave q) t d u ∧ project c.a (byteView u.mem) = after

structure DepartEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) : Prop where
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
  entry : ∀ t : Cpu, Same c s t.mem → t.ms = none → DepartSite c t → before (project c.a (byteView t.mem)) →
    PeerDown.Inputs (c.a.departure (c.frame+64)) (byteView t.mem).read64 →
    PeerDown.X86_64.Boundary rights (c.leave c.a.q.down) t ∧ ∀ x, (c.leave c.a.q.down).owned x → c.nested x ∨ c.a.writes x

structure DepartRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : PeerDown.X86_64.Boundary rights (c.leave c.a.q.down) t
  site : DepartSite c t
  run : ∃ xs plan d, PeerDown.X86_64.Execution rights (c.leave c.a.q.down) t xs plan d u ∧
    PeerDown.X86_64.Nested rights (c.leave c.a.q.down) plan d ∧ PeerDown.X86_64.Bounded (c.leave c.a.q.down) xs plan d

def leaveEvents (c : Call) :=
  departureEvents c ++ columnEvents c ++ downFieldsEvents c ++ peerFieldEvents c ++ departArgsEvents c ++ departCallEvents c

end Libp2p.ConnTeardown.X86_64
