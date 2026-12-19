import Models.OnDisconnectHistory
import Models.OnDisconnectRISCV64Sites
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


structure OtherEnvironment (c : Call) (p : Mapping) (s : Machine) (before : States c.a) (r : Round) : Prop where
  entry : ∀ t : Machine, Stable p s t → Same c p s t → OtherSite c t →
    before (project c.a (view p t)) →
    (view p t).read64 (c.frame+64) = index c.a.q →
    (view p t).read64 (c.frame+72) = word (first c.a.q) → PeerOther.RISCV64.EntryBoundary p t c.other c.a.state (c.frame+64) (c.frame+80) c.otherRet c.a.extent c.a.q.connections (first c.a.q) r.entries

structure OtherRun (c : Call) (p : Mapping) (r : Round) (t u : Machine) : Prop where
  entry : PeerOther.RISCV64.EntryBoundary p t c.other c.a.state (c.frame+64) (c.frame+80) c.otherRet c.a.extent c.a.q.connections (first c.a.q) r.entries
  site : OtherSite c t
  key : (view p t).read64 (c.frame+64) = index c.a.q
  ran : PeerOther.RISCV64.Run p t u c.other c.a.state (c.frame+64) (c.frame+80) c.otherRet c.a.q.connections (first c.a.q) r.entries
  bound : (PeerOther.RISCV64.events p t c.other c.a.state (c.frame+64) (c.frame+80) c.a.q.connections (first c.a.q) r.entries).length ≤ 11 * r.entries.length + 10

end Libp2p.OnDisconnect.RISCV64
