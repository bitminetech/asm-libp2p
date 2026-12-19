import Reference.Shuffle

namespace Libp2p.Shuffle

theorem pick_lt (key : Key) (c : Word) (n : Nat) (pos : 0 < n) (fit : n ≤ 65536) :
    pick key c n < n := by
  unfold pick RandomBelow.reference
  rw [BitVec.toNat_umod,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  exact Nat.mod_lt _ pos

theorem exchange_inverse (i j k : Nat) : exchange i j (exchange i j k) = k := by
  unfold exchange
  split <;> split <;> simp_all <;> omega

theorem order_perm (key : Key) (c : Word) (n : Nat) :
    (∀ ⦃a b⦄, order key c n a = order key c n b → a = b) ∧
    (∀ a, ∃ b, order key c n b = a) := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    match n with
    | 0 | 1 => exact ⟨fun _ _ e => e,fun a => ⟨a,rfl⟩⟩
    | n+2 =>
      rw [order]
      have smaller := ih (n+1) (by omega) (c+1)
      constructor
      · intro a b eq
        apply smaller.1
        exact (exchange_inverse _ _ _).symm.trans
          ((congrArg (exchange (pick key c (n+2)) (n+1)) eq).trans (exchange_inverse _ _ _))
      · intro a
        obtain ⟨b,h⟩ := smaller.2 (exchange (pick key c (n+2)) (n+1) a)
        exact ⟨b,by rw [Function.comp_apply,h,exchange_inverse]⟩

theorem order_outside (key : Key) (c : Word) (n : Nat) (fit : n ≤ 65536)
    (i : Nat) (hi : n ≤ i) : order key c n i = i := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      rw [order, Function.comp_apply,ih (n+1) (by omega) _ (by omega) (by omega)]
      have := pick_lt key c (n+2) (by omega) fit
      unfold exchange
      split <;> first | omega | split <;> omega

theorem next_step (c : Word) (n : Nat) : next (c+1) (n+1) = next c (n+2) := by
  simp only [next,word,Nat.succ_sub_one]
  rw [BitVec.add_assoc,BitVec.ofNat_add,BitVec.add_comm (1 : Word)]
  rfl

end Libp2p.Shuffle
