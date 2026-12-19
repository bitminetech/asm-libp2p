import Proofs.PeerDownClose

namespace Libp2p.PeerDown

def Args.inPeer (a : Args) (b : Word) := covers a.peer 184 b

def Args.unlinked (a : Args) (b : Word) :=
  covers (a.peer+8) 8 b ∨ covers (a.peer+80) 8 b ∨ covers (a.peer+88) 8 b

def Args.cleaned (a : Args) (b : Word) :=
  (a.inPeer b ∧ ∃ y, a.peerWrite y ∧ covers y 8 b) ∨ covers a.child.cell a.q.release.span b

theorem Args.peerPart {a : Args} {x b : Word} (h : a.peerWrite x) (hb : covers x 8 b) :
    a.inPeer b := by
  obtain ⟨j,hj,rfl⟩ := hb
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ⟨j,by omega,rfl⟩
  · exact ⟨8+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact ⟨80+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact ⟨88+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
  · exact ⟨152+j,by omega,by rw [GossipPeerDown.word,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩

theorem Args.cleanWord {a : Args} {x b : Word} (h : a.peerWrite x) (hb : covers x 8 b) :
    a.cleaned b := .inl ⟨peerPart h hb,x,h,hb⟩

theorem Args.unlinkedClean {a : Args} (b : Word) (h : a.unlinked b) : a.cleaned b := by
  rcases h with h|h|h
  · exact cleanWord (.inr (.inl rfl)) h
  · exact cleanWord (.inr (.inr (.inl rfl))) h
  · exact cleanWord (.inr (.inr (.inr (.inl rfl)))) h

theorem Args.unlinkedPeer {a : Args} {b : Word} (h : a.unlinked b) : a.inPeer b := by
  rcases h with h|h|h
  · exact peerPart (.inr (.inl rfl)) h
  · exact peerPart (.inr (.inr (.inl rfl))) h
  · exact peerPart (.inr (.inr (.inr (.inl rfl)))) h

theorem Args.cleanChange {a : Args} (b : Word) (h : a.cleaned b) : a.changes b :=
  .inr (.inr (Or.elim h (fun p => Or.inr p.2) Or.inl))

theorem Args.cleanState {a : Args} (g : Geometry a) (b : Word) (h : a.cleaned b) : a.stateBytes b :=
  Or.elim h (fun p => (g.peerLayout _ p.1).1) (g.rowLayout b)

theorem Original.unlink {a : Args} {m n : View} (g : Geometry a) (h : Original a m)
    (keep : ∀ x, a.dataWord x ∨ a.input x → (∀ b, covers x 8 b → ¬a.unlinked b) → n x = m x) :
    Original a n := by
  have req (x : Word) (hx : a.child.input x) : n x = m x :=
    keep x (.inr (.inl hx)) fun b hb hu => (g.privateRequest b
      (within48 (g.gossip.withinInput x hx b hb))).1 (Args.cleanState g b (Args.unlinkedClean b hu))
  refine ⟨(req _ (.inl rfl)).trans h.index,(req _ (.inr (.inl rfl))).trans h.now,
    (req _ (.inr (.inr (.inl rfl)))).trans h.count,
    (req _ (.inr (.inr (.inr (.inl rfl))))).trans h.cell,
    (keep _ (.inl (.inr (.inr (.inl rfl)))) ?_).trans h.scoring,
    (keep _ (.inl (.inr (.inr (.inr (.inl rfl))))) ?_).trans h.retention,
    (keep _ (.inl (.inl (.inl (.inl rfl)))) ?_).trans h.generation,
    (keep _ (.inl (.inr (.inl rfl))) ?_).trans h.length⟩
  · exact fun b hb hu => (g.config b (.inl hb)).2.2.1 (Args.unlinkedPeer hu)
  · exact fun b hb hu => (g.config b (.inr hb)).2.2.1 (Args.unlinkedPeer hu)
  all_goals
    rintro _ ⟨j,hj,rfl⟩ (⟨k,hk,eq⟩|⟨k,hk,eq⟩|⟨k,hk,eq⟩)
    all_goals unfold GossipPeerDown.word at eq; bv_omega

end Libp2p.PeerDown
