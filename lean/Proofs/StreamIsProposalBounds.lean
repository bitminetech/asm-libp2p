import Proofs.StreamIsProposalReference

namespace Libp2p.StreamIsProposal

theorem comparison_bound {α : Type} (probe : List α) (pair : Word → Word → List α)
    (next : List α) (width : Nat)
    (cost : ∀ l r, probe.length + (pair l r).length + next.length ≤ width)
    (l r : Word) (xs ys : Bytes) :
    (comparePath probe pair next l r xs ys).length ≤ width * xs.length + probe.length := by
  induction xs generalizing l r ys with
  | nil => simp [comparePath]
  | cons x xs ih =>
    cases ys with
    | nil => simp [comparePath]
    | cons y ys =>
      have h := ih (l+1) (r+1) ys
      have c := cost l r
      rw [comparePath, List.length_cons, Nat.mul_succ]
      split <;> simp only [List.length_append,List.length_nil] <;> omega

end Libp2p.StreamIsProposal
