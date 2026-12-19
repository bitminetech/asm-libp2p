import Models.OnUnsubscribeX86_64History

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

/-- A typed description of the allocator and table snapshots consumed by
    the callees. Only prefixes of the reference computation are used. -/
structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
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
  rounding : mxcsrRC s.mxcsr = 0
  gradual : s.mxcsr &&& 0x8040#32 = 0
  masked : (s.mxcsr >>> 7) &&& 0x3f#32 = 0x3f#32
  prune : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : Cpu,
    Same c s t.mem → t.ms = none →
    PruneSite c t → beforeRow c s i j (project c.a (byteView t.mem)) →
    PruneTo.Valid (c.a.q.row j).prune →
    PruneTo.Inputs (byteView t.mem).read64 c.a.state (c.frame+80) (c.a.q.row j).prune →
    PruneTo.X86_64.Boundary rights c.prune t (c.a.q.row j).prune ∧
    ∀ x, PruneTo.X86_64.owned t (c.a.q.row j).prune x → c.nested x ∨ c.a.writes x
  remove : ∀ i, active c.a.q i → ∀ j, j < c.a.q.peers → joined (c.a.q.row j) → ∀ t : Cpu,
    Same c s t.mem → t.ms = none →
    t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32 →
    RemoveSite c i j t → afterPrune c s i j (project c.a (byteView t.mem)) →
    MeshRemove.valid (c.a.q.row j).leave →
    MeshRemove.Inputs (byteView t.mem).read64 (c.a.cell i j) (c.a.topic i) (c.frame+96) (c.a.state+920) (c.a.q.row j).leave →
    MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.row j).leave ∧
    ∀ x, MeshRemove.X86_64.owned t x → c.nested x ∨ c.a.writes x
  announce : ∀ i, active c.a.q i → ∀ t : Cpu,
    Same c s t.mem → t.ms = none →
    AnnounceSite c t → afterPeers c s i (project c.a (byteView t.mem)) →
    GSAnnounce.Valid c.a.q.announce →
    GSAnnounce.Header (byteView t.mem).read64 (c.frame+56) c.a.q.announce →
    GSAnnounce.X86_64.Boundary rights c.announce t c.a.q.announce ∧
    ∀ x, GSAnnounce.X86_64.owned t c.a.q.announce x → c.nested x ∨ c.a.writes x

end Libp2p.OnUnsubscribe.X86_64
