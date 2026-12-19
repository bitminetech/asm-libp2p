import Proofs.ShuffleOrder

namespace Libp2p.Shuffle

theorem final_pick (k : Key) (c : Word) (n : Nat) (fit : n+2 ≤ 65536) :
    order k c (n+2) (n+1) = pick k c (n+2) := by
  rw [order,Function.comp_apply,order_outside k _ (n+1) (by omega) _ (by omega)]
  unfold exchange
  split <;> simp_all

/-- Knowing the permutation reveals all selected indices, even for self-swaps.
    No key or counter equality is needed to equate two address traces. -/
theorem choices_of_order (k l : Key) (c d : Word) (n : Nat) (fit : n ≤ 65536)
    (h : ∀ i, i < n → order k c n i = order l d n i) :
    choices k c n = choices l d n := by
  induction n using Nat.strongRecOn generalizing c d with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      have same := h (n+1) (by omega)
      rw [final_pick k c n fit,final_pick l d n fit] at same
      rw [choices,choices,same]
      apply congrArg (List.cons _)
      apply ih _ (by omega) _ _ (by omega)
      intro i hi
      have eq := h i (by omega)
      rw [order,order,Function.comp_apply,Function.comp_apply,same] at eq
      have back := congrArg (exchange (pick l d (n+2)) (n+1)) eq
      rw [exchange_inverse,exchange_inverse] at back
      exact back

end Libp2p.Shuffle
