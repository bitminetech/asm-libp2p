import Proofs.PeerDownRecord

namespace Libp2p.PeerDown

def Args.fixed (a : Args) (b : Word) :=
  (a.stateBytes b ∧ ¬a.child.changes b) ∨ covers a.request 48 b

structure Original (a : Args) (m : View) : Prop where
  index : m a.request = a.q.departure.peer
  now : m (a.request+8) = a.q.departure.now
  count : m (a.request+16) = word a.q.departure.rows.length
  cell : m (a.request+24) = word a.q.departure.cellOffset
  scoring : m (a.state+920) = a.q.departure.scoring
  retention : m (a.state+984) = a.q.retention
  generation : m a.peer = (1#32 ++ a.q.generation)
  length : m (a.peer+16) = word a.q.id.length

theorem childWithin {a : Args} (g : Geometry a) {b : Word} (h : a.child.changes b) :
    a.stateBytes b := by
  obtain ⟨y,w,l⟩ := h
  exact g.gossip.withinState y (GossipPeerDown.changeData w) b l

theorem peerPart {a : Args} (g : Geometry a) {i : Nat} (hi : i+8 ≤ 184)
    {b : Word} (h : covers (a.peer+word i) 8 b) : a.fixed b := by
  obtain ⟨j,hj,rfl⟩ := h
  have within : covers a.peer 184 (a.peer+word i+word j) :=
    ⟨i+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact .inl ⟨(g.peerLayout _ within).1,(g.peerLayout _ within).2.1⟩

theorem original {a : Args} {m n : View} (g : Geometry a) (h : Inputs a m)
    (keep : ∀ x, a.dataWord x ∨ a.input x → (∀ b, covers x 8 b → a.fixed b) → n x = m x) :
    Original a n := by
  have req (x : Word) (hx : a.child.input x) : n x = m x :=
    keep x (.inr (.inl hx)) fun b hb => .inr (within48 (g.gossip.withinInput x hx b hb))
  have config (x : Word) (hx : x = a.child.scoring ∨ x = a.state+984) : n x = m x := by
    apply keep
    · rcases hx with rfl|rfl
      · exact .inl (.inr (.inr (.inl rfl)))
      · exact .inl (.inr (.inr (.inr (.inl rfl))))
    intro b hb
    have zone := g.config b (by rcases hx with rfl|rfl;exact .inl hb;exact .inr hb)
    exact .inl ⟨zone.1,zone.2.1⟩
  refine ⟨(req _ (.inl rfl)).trans h.gossip.id,(req _ (.inr (.inl rfl))).trans h.gossip.now,
    (req _ (.inr (.inr (.inl rfl)))).trans h.gossip.count,
    (req _ (.inr (.inr (.inr (.inl rfl))))).trans h.gossip.cell,
    (config _ (.inl rfl)).trans h.gossip.scoring,(config _ (.inr rfl)).trans h.retain,
    (keep _ (.inl (.inl (.inl (.inl rfl)))) ?_).trans h.slot,
    (keep _ (.inl (.inr (.inl rfl))) ?_).trans h.length⟩
  · exact fun _ hb => peerPart g (i:=0) (by decide) (by simpa [word] using hb)
  · exact fun _ hb => peerPart g (i:=16) (by decide) hb

end Libp2p.PeerDown
