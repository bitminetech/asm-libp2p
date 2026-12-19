import Models.OnUnsubscribeARM64History

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

/-- A typed description of the allocator and table snapshots consumed by
    the callees. Only prefixes of the reference computation are used. -/
structure Environment (c : Call) (s : State) : Prop where
  member : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → ∀ m,
    beforeRow c s i j (project c.a m) →
    m.read64 (c.a.cell i j) = (c.a.q.row j).leave.departure.member
  pruneFields : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ m,
    beforeRow c s i j (project c.a m) →
    m.read64 (c.a.state+1328) = word c.a.peerStart ∧
    m.read64 (c.a.state+1344) = word c.a.topicStart ∧
    m.read64 (c.a.state+1352) = word c.a.q.count ∧
    m.read64 (c.a.state+1360) = word c.a.matrix ∧
    m.read64 (PruneTo.cell c.a.state (c.a.q.row j).prune+16) = (c.a.q.row j).prune.previous
  leaveFields : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ m,
    afterPrune c s i j (project c.a m) → m.read64 (c.frame+96) = c.a.q.now →
    MeshRemove.Inputs m.read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave
  prune : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : State,
    Same c s t.mem → t.status = .Running →
    PruneSite c t → beforeRow c s i j (project c.a t.mem) →
    PruneTo.Valid (c.a.q.row j).prune →
    PruneTo.Inputs t.mem.read64 c.a.state (c.frame+80) (c.a.q.row j).prune →
    PruneTo.ARM64.CallBoundary c.prune t (c.a.q.row j).prune ∧
    ∀ x, PruneTo.ARM64.owned t (c.a.q.row j).prune x → c.nested x ∨ c.a.writes x
  remove : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : State,
    Same c s t.mem → t.status = .Running →
    RemoveSite c i j t → afterPrune c s i j (project c.a t.mem) →
    MeshRemove.valid (c.a.q.row j).leave →
    MeshRemove.Inputs t.mem.read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave →
    MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.row j).leave ∧
    ∀ x, MeshRemove.ARM64.owned t x → c.nested x ∨ c.a.writes x
  announce : ∀ i, active c.a.q i → ∀ t : State,
    Same c s t.mem → t.status = .Running →
    AnnounceSite c t → afterPeers c s i (project c.a t.mem) →
    GSAnnounce.Valid c.a.q.announce →
    GSAnnounce.Header t.mem.read64 (c.frame+56) c.a.q.announce →
    GSAnnounce.ARM64.CallBoundary c.announce t c.a.q.announce ∧
    ∀ x, GSAnnounce.ARM64.owned t c.a.q.announce x → c.nested x ∨ c.a.writes x

end Libp2p.OnUnsubscribe.ARM64
