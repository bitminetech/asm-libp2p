import Proofs.GSRpcWords
namespace Libp2p.GSRpc

theorem stepsBound {α : Type} (a : List α) (h : a.length ≤ 4) (n : Nat) :
    (steps a a n).length ≤ 4*n := by
  induction n with
  | zero => simp [steps]
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ => rw [steps,List.length_append]; omega

theorem writesBound {α : Type} (a d : Word → List α) (h : ∀ p, (a p).length ≤ 8)
    (g : ∀ p, (d p).length ≤ 8) (p : Word) (n : Nat) :
    (writes a d p n).length ≤ 8*n := by
  induction n generalizing p with
  | zero => simp [writes]
  | succ n ih =>
    cases n with
    | zero => exact g _
    | succ =>
      rw [writes,List.length_append]
      have := h p
      have := ih (p+1)
      omega

end Libp2p.GSRpc
