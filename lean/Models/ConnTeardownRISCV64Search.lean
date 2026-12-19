import Models.ConnTeardownHistory
import Models.ConnTeardownRISCV64Sites
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def detached (c : Call) (before : States c.a) :=
  writeState c.a before (c.a.connection+16) (-1)

structure PeerEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) : Prop where
  peer : ∀ m, before (project c.a m) → m.read64 (c.a.connection+16) = c.a.q.peer
  flags : c.a.q.peer = -1 → ∀ m, before (project c.a m) → m.read64 (c.a.connection+8) = c.a.q.flags
  primaryData : c.a.q.peer ≠ -1 → ∀ m, detached c before (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.q.peers ∧ m.read64 (c.a.peer+8) = c.a.q.primary ∧
    m.read64 (c.a.state+1296) = word c.a.q.connections
  entry : primary c.a.q → ∀ t : Machine, Stable p s t → Same c p s t → SearchSite c t →
    detached c before (project c.a (view p t)) →
    (view p t).read64 (c.frame+64) = c.a.q.peer →
    (view p t).read64 (c.frame+72) = word (conn c.a.q) → PeerOther.RISCV64.EntryBoundary p t c.search c.a.state (c.frame+64) (c.frame+80) c.searchRet c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries

structure SearchRun (c : Call) (p : Mapping) (t u : Machine) : Prop where
  entry : PeerOther.RISCV64.EntryBoundary p t c.search c.a.state (c.frame+64) (c.frame+80) c.searchRet c.a.extent c.a.q.connections (conn c.a.q) c.a.q.entries
  site : SearchSite c t
  key : (view p t).read64 (c.frame+64) = c.a.q.peer
  ran : PeerOther.RISCV64.Run p t u c.search c.a.state (c.frame+64) (c.frame+80) c.searchRet c.a.q.connections (conn c.a.q) c.a.q.entries
  bound : (PeerOther.RISCV64.events p t c.search c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (conn c.a.q) c.a.q.entries).length ≤ 11 * c.a.q.entries.length + 10

end Libp2p.ConnTeardown.RISCV64
