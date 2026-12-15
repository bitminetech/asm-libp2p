import Proofs.StreamIsProposalBounds

namespace Libp2p.StreamIsProposal

theorem compare_mem {α : Type} {a : α} {probe next : List α} {pair : Word → Word → List α}
    {l r : Word} {xs ys : Bytes} (seen : a ∈ comparePath probe pair next l r xs ys) :
    a ∈ probe ++ next ∨ ∃ j, j < xs.length ∧ j < ys.length ∧
      a ∈ pair (l + BitVec.ofNat 64 j) (r + BitVec.ofNat 64 j) := by
  induction xs generalizing l r ys with
  | nil => exact .inl (List.mem_append_left _ seen)
  | cons x xs ih =>
    cases ys with
    | nil => exact .inl (List.mem_append_left _ seen)
    | cons y ys =>
      rw [comparePath] at seen
      rcases List.mem_append.mp seen with curr|more
      · rcases List.mem_append.mp curr with here|here
        · exact .inl (List.mem_append_left _ here)
        · exact .inr ⟨0,by simp,by simp,by simpa using here⟩
      split at more
      · rcases List.mem_append.mp more with step|later
        · exact .inl (List.mem_append_right _ step)
        rcases ih later with static|⟨j,hj,hk,inPair⟩
        · exact .inl static
        refine .inr ⟨j+1,by simpa using hj,by simpa using hk,?_⟩
        simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using inPair
      · contradiction

theorem extent_bound {q : Request} (_v : Valid q) : 8 ≤ q.extent ∧ 8 + q.entry.length ≤ q.extent := by
  have := q.entry.fits
  simp only [Request.extent]
  omega

end Libp2p.StreamIsProposal
