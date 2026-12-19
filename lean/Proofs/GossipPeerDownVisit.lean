import Proofs.GossipPeerDownView

namespace Libp2p.GossipPeerDown

variable {a : Args} {c t : Word} {r : Row} {rs : List Row} {m n : View}

theorem viewWrites (a : Args) : Writes a id writeView :=
  ⟨fun _ _ _ _ _ _ => rfl⟩

theorem update_agrees (p : Profile) (occ : a.atRow c t r) (h : agrees a m n) :
    agrees a (update p writeView c t r m) (update p writeView c t r n) := by
  unfold update
  split
  · apply (viewWrites a).finish occ
    split
    · exact (viewWrites a).apply occ p h
    · exact h
  · exact h

theorem visit_agrees (p : Profile) (loc : Suffix a.cell a.topic a.q.rows c t rs)
    (h : agrees a m n) :
    agrees a (visit p writeView c t rs m) (visit p writeView c t rs n) := by
  induction rs generalizing c t m n with
  | nil => exact h
  | cons r rs ih =>
    rw [visit,visit]
    exact ih loc.next (update_agrees p ⟨rs,loc⟩ h)

theorem scoring_kept (p : Profile) (g : Geometry a) (occ : a.atRow c t r)
    (h : agrees a n (update p writeView c t r m)) : n a.scoring = m a.scoring := by
  refine (h _ (.inl rfl)).trans (update_other p r m ?_)
  intro w
  have k : rowWord c t a.scoring := by
    simp only [rowWrite] at w
    rcases w with h|h|h|h|h|h <;> simp [rowWord,cellWord,topicWord,h]
  exact (g.apart _ _ _ occ _ k).1 rfl

end Libp2p.GossipPeerDown
