import Proofs.ScoreDecayWords

namespace Libp2p.ScoreDecay

theorem Plan.guard {q : Request} {s t : Spot} {es : List Edge} {js : List Job}
    (p : Plan q s t es js) {k : Edge} (h : k ∈ es) : k.ok q := by
  induction p with
  | nil => contradiction
  | cons _ valid _ ih =>
    rcases List.mem_cons.mp h with rfl|tail
    · exact valid
    · exact ih tail
  | append _ _ ih ih' => exact (List.mem_append.mp h).elim ih ih'

theorem slotOf {q : Request} {k : Edge} (h : k.ok q)
    {j : Job} (hj : j ∈ k.work q) : Slot q j := by
  cases k <;> simp only [Edge.work,List.mem_singleton,List.not_mem_nil] at hj <;> try contradiction
  all_goals subst j
  all_goals first | exact Slot.peer _ h | exact Slot.topic _ _ h.1 h.2 _ (by simp [counters])

end Libp2p.ScoreDecay
