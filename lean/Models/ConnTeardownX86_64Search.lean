import Models.ConnTeardownHistory
import Models.ConnTeardownX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def searchRights (rights : Rights) : PeerOther.X86_64.Rights := ⟨rights.read,rights.write,rights.execute⟩


def detached (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+16) (-1)

structure PeerEnvironment (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) : Prop where
  peer : ∀ m, before (project c.a m) → m.read64 (c.a.connection+16) = c.a.q.peer
  flags : c.a.q.peer = -1 → ∀ m, before (project c.a m) → m.read64 (c.a.connection+8) = c.a.q.flags
  primaryData : c.a.q.peer ≠ -1 → ∀ m, detached c before (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.q.peers ∧ m.read64 (c.a.peer+8) = c.a.q.primary ∧
    m.read64 (c.a.state+1296) = word c.a.q.connections
  entry : primary c.a.q → ∀ t : Cpu, Same c s t.mem → t.ms = none → SearchSite c t →
    detached c before (project c.a (byteView t.mem)) →
    (byteView t.mem).read64 (c.frame+64) = c.a.q.peer →
    (byteView t.mem).read64 (c.frame+72) = word (conn c.a.q) → PeerOther.X86_64.Boundary (searchRights rights) c.search t c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries

structure SearchRun (rights : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : PeerOther.X86_64.Boundary (searchRights rights) c.search t c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries
  site : SearchSite c t
  key : (byteView t.mem).read64 (c.frame+64) = c.a.q.peer
  ran : PeerOther.X86_64.Run (searchRights rights) c.search t u c.a.q.connections (conn c.a.q) c.a.q.entries
  bound : (PeerOther.X86_64.events c.search t c.a.q.connections (conn c.a.q) c.a.q.entries).length ≤ 11 * (c.a.q.entries.length + 1) + 7

end Libp2p.ConnTeardown.X86_64
