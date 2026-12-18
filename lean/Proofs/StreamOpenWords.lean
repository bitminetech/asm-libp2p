import Requirements.StreamOpen

namespace Libp2p.StreamOpen

theorem header_length : header.length = 19 := by decide +kernel

theorem success (q : Request) :
    opened q ≠ 0 ↔ ready q ∧ StreamPropose.status q.offer = 0 := by
  unfold opened outcome ready
  grind

theorem correct {q : Request} (alloc : StreamNew.Outcome (create q))
    (first : slot q ≠ 0 → StreamMsOut.Correct (hello q))
    (second : ready q → StreamPropose.Correct q.offer)
    (empty : slot q = 0 → HeapFree.Outcome q.unused) : Correct q := by
  refine ⟨alloc, success q, ?_, ?_, empty⟩
  · have h := success q
    unfold ready at h
    unfold release
    grind
  · intro ok
    obtain ⟨h, p⟩ := (success q).mp ok
    exact ⟨by rw [opened, outcome, if_neg h.1, if_neg (not_not_intro h.2), if_neg (not_not_intro p), if_pos rfl], first h.1, second h⟩

end Libp2p.StreamOpen
