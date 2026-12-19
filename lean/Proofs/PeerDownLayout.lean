import Requirements.PeerDown
import Proofs.GossipPeerDownLayout

namespace Libp2p.PeerDown

theorem prepareGossip {a : Args} {m n : View} (h : Inputs a m)
    (state : GossipPeerDown.agrees a.child n m)
    (req : ∀ x, a.child.input x → n x = m x) : GossipPeerDown.Inputs a.child n := by
  have clock := req a.child.time (.inr (.inl rfl))
  have cfg := state a.child.scoring (.inl rfl)
  refine ⟨(req _ (.inl rfl)).trans h.gossip.id,clock.trans h.gossip.now,cfg.trans h.gossip.scoring,
    (req _ (.inr (.inr (.inl rfl)))).trans h.gossip.count,
    (req _ (.inr (.inr (.inr (.inl rfl))))).trans h.gossip.cell,
    (req _ (.inr (.inr (.inr (.inr rfl))))).trans h.gossip.topic,
    (state _ (.inr (.inl rfl))).trans h.gossip.header,?_,?_⟩
  · intro i hi
    rw [state _ (.inr (.inr (.inl ⟨i,hi,rfl⟩)))]
    exact h.gossip.promises i hi
  · apply h.gossip.rows.keep clock cfg
    intro d u z zs loc x hx
    exact state x (.inr (.inr (.inr ⟨d,u,z,⟨zs,loc⟩,hx⟩)))

theorem Args.childData {a : Args} {x : Word} (h : a.child.dataWord x) : a.dataWord x :=
  .inr (.inr (.inr (.inr (.inr h))))

theorem within48 {q x : Word} (h : covers q 40 x) : covers q 48 x := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by omega,rfl⟩

end Libp2p.PeerDown
