import Reference.SendsPartial

namespace Libp2p.SendsPartial

abbrev FlagsInput := PartialFlags.Input

structure View (i j : FlagsInput) : Prop where
  state : i.state = j.state
  query : i.query = j.query
  output : i.output = j.output
  enabled : i.enabled = j.enabled
  peer : i.peer = j.peer
  topic : i.topic = j.topic
  peerTable : i.peerTable = j.peerTable
  peerCount : i.peerCount = j.peerCount
  topicCount : i.topicCount = j.topicCount
  subscriptionTable : i.subscriptionTable = j.subscriptionTable
  capability : i.enabled ≠ 0 → i.capability = j.capability
  subscription : i.enabled ≠ 0 → i.subscription = j.subscription

theorem View.capabilityAddr {i j : FlagsInput} (v : View i j) :
    i.capabilityAddress = j.capabilityAddress := by
  unfold PartialFlags.Input.capabilityAddress
  rw [v.state, v.peerTable, v.peer]

theorem View.subscriptionAddr {i j : FlagsInput} (v : View i j) :
    i.subscriptionAddress = j.subscriptionAddress := by
  unfold PartialFlags.Input.subscriptionAddress
  rw [v.state, v.subscriptionTable, v.peer, v.topicCount, v.topic]

theorem View.result {i j : FlagsInput} (v : View i j) : i.result = j.result := by
  unfold PartialFlags.Input.result
  rw [← v.enabled]
  by_cases h : i.enabled = 0
  · simp [PartialFlags.value, h]
  · rw [v.capability h, v.subscription h]

theorem view_of_reads {i j : FlagsInput} {bytes : Nat}
    (layout : i.Geometry bytes) (index : i.topic.toNat < i.topicCount.toNat)
    (state : i.state = j.state) (query : i.query = j.query) (output : i.output = j.output)
    (readState : ∀ n, n + 8 ≤ bytes →
      i.read (PartialFlags.offset i.state n) = j.read (PartialFlags.offset i.state n))
    (readQuery : ∀ n, n + 8 ≤ 16 →
      i.read (PartialFlags.offset i.query n) = j.read (PartialFlags.offset i.query n)) :
    View i j := by
  have limit (n : Nat) (bound : n + 8 ≤ 1368) : n + 8 ≤ bytes :=
    Nat.le_trans bound layout.header
  have cfg : i.enabled = j.enabled := by unfold PartialFlags.Input.enabled; rw [← state]; exact readState _ (limit _ (by decide))
  have peer : i.peer = j.peer := by unfold PartialFlags.Input.peer; rw [← query]; exact readQuery _ (by decide)
  have topic : i.topic = j.topic := by unfold PartialFlags.Input.topic; rw [← query]; exact readQuery _ (by decide)
  have pt : i.peerTable = j.peerTable := by unfold PartialFlags.Input.peerTable; rw [← state]; exact readState _ (limit _ (by decide))
  have pn : i.peerCount = j.peerCount := by unfold PartialFlags.Input.peerCount; rw [← state]; exact readState _ (limit _ (by decide))
  have tn : i.topicCount = j.topicCount := by unfold PartialFlags.Input.topicCount; rw [← state]; exact readState _ (limit _ (by decide))
  have st : i.subscriptionTable = j.subscriptionTable := by unfold PartialFlags.Input.subscriptionTable; rw [← state]; exact readState _ (limit _ (by decide))
  refine ⟨state, query, output, cfg, peer, topic, pt, pn, tn, st, ?_, ?_⟩
  · intro enabled
    unfold PartialFlags.Input.capability PartialFlags.Input.capabilityAddress
    rw [← state, ← pt, ← peer]
    exact readState _ (PartialFlags.peer_read_fits (layout.activeTables enabled) (layout.activePeer enabled))
  · intro enabled
    unfold PartialFlags.Input.subscription PartialFlags.Input.subscriptionAddress
    rw [← state, ← st, ← peer, ← tn, ← topic]
    exact readState _ (PartialFlags.subscription_read_fits (layout.activeTables enabled) (layout.activePeer enabled) index)

theorem View.geometry {i j : FlagsInput} {bytes : Nat} (v : View i j)
    (h : i.Geometry bytes) (index : i.topic.toNat < i.topicCount.toNat) : j.Geometry bytes := by
  refine ⟨v.state ▸ h.stateAligned, v.query ▸ h.queryAligned, v.output ▸ h.outputAligned,
    v.state ▸ h.stateSpan, v.query ▸ h.querySpan, v.output ▸ h.outputSpan, h.header, ?_, ?_, ?_⟩
  · intro active
    rw [← v.peer, ← v.peerCount]
    exact h.activePeer (v.enabled ▸ active)
  · intro _ _
    rw [← v.topic, ← v.topicCount]
    exact index
  · intro active
    rw [← v.peerTable, ← v.peerCount, ← v.topicCount, ← v.subscriptionTable]
    exact h.activeTables (v.enabled ▸ active)

end Libp2p.SendsPartial
