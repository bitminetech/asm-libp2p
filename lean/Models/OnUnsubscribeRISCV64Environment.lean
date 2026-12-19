import Models.OnUnsubscribeRISCV64History
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- A typed description of the allocator and table snapshots consumed by
    the callees. Only prefixes of the reference computation are used. -/
structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  member : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → ∀ m,
    beforeRow c p s i j (project c.a m) →
    m.read64 (c.a.cell i j) = (c.a.q.row j).leave.departure.member
  pruneFields : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ m,
    beforeRow c p s i j (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.peerStart ∧
    m.read64 (c.a.state+1344) = word c.a.topicStart ∧
    m.read64 (c.a.state+1352) = word c.a.q.count ∧
    m.read64 (c.a.state+1360) = word c.a.matrix ∧
    m.read64 (PruneTo.cell c.a.state (c.a.q.row j).prune+16) = (c.a.q.row j).prune.previous
  leaveFields : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ m,
    afterPrune c p s i j (project c.a m) → m.read64 (c.frame+96) = c.a.q.now →
    MeshRemove.Inputs m.read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave
  prune : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : Machine,
    Stable p s t → Same c p s t →
    PruneSite c t → beforeRow c p s i j (project c.a (view p t)) →
    PruneTo.Valid (c.a.q.row j).prune →
    PruneTo.Inputs (view p t).read64 c.a.state (c.frame+80) (c.a.q.row j).prune →
    PruneTo.RISCV64.Boundary (c.pruneCall j) p t ∧
    ∀ x, (c.pruneCall j).owned x → c.nested x ∨ c.a.writes x
  remove : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : Machine,
    Stable p s t → Same c p s t → ScoreInvalid.RISCV64.Initialized t →
    RemoveSite c i j t → afterPrune c p s i j (project c.a (view p t)) →
    MeshRemove.valid (c.a.q.row j).leave →
    MeshRemove.Inputs (view p t).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave →
    MeshRemove.RISCV64.Boundary (c.leave i j) p t ∧
    ∀ x, (c.leave i j).owned x → c.nested x ∨ c.a.writes x
  announce : ∀ i, active c.a.q i → ∀ t : Machine,
    Stable p s t → Same c p s t →
    AnnounceSite c t → afterPeers c p s i (project c.a (view p t)) →
    GSAnnounce.Valid c.a.q.announce →
    GSAnnounce.Header (view p t).read64 (c.frame+56) c.a.q.announce →
    GSAnnounce.RISCV64.Boundary (c.broadcast) p t ∧
    ∀ x, (c.broadcast).owned x → c.nested x ∨ c.a.writes x

end Libp2p.OnUnsubscribe.RISCV64
