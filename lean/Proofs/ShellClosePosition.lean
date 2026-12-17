import Proofs.ShellCloseBounds

namespace Libp2p.ShellClose

def Needed (lo j : Nat) :=
  j = 8 ∨ j = 24 ∨ j = 72 ∨ j = 88 ∨ (lo ≤ j ∧ (j+8 ≤ 72 ∨ 104 ≤ j))

def index (c p : Word) := (p-c).toNat

theorem index_eq (c : Word) (i : Nat) (small : i < 2^64) : index c (c+word i) = i := by
  rw [index,BitVec.add_comm c,BitVec.add_sub_cancel,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem Span.info {c p d : Word} {len n : Nat} (h : Span c len p d (n+1)) (small : len < 2^64) :
    ∃ i, p = c+word i ∧ i+8 ≤ len ∧ Needed (index c p) i ∧
      ∀ j, Needed (index c (advance p d (n+1))) j →
        Needed (index c p) j ∧ (i+8 ≤ j ∨ j+8 ≤ i) ∧
        (d ≠ 0 → i+24 ≤ len ∧ (i+24 ≤ j ∨ j+8 ≤ i+16)) := by
  by_cases hd : d = 0
  · subst d
    simp only [Span,if_true] at h
    obtain ⟨hn,hl,rfl⟩ := h
    let i := 264 - (8*(n+1) + if 20 < n+1 then 32 else 0)
    have range : 40 ≤ i ∧ i + 8 ≤ 264 ∧ (i+8 ≤ 72 ∨ 104 ≤ i) := by
      unfold i
      split <;> omega
    have next : i+8 ≤ index c (advance (c+word i) 0 (n+1)) := by
      simp only [advance,if_true]
      split
      · rw [show c+word i+8+32 = c+word (i+40) by simp [word,BitVec.ofNat_add,BitVec.add_assoc],
          index_eq _ _ (by omega)]
        omega
      · rw [show c+word i+8 = c+word (i+8) by simp [word,BitVec.ofNat_add,BitVec.add_assoc],
          index_eq _ _ (by omega)]
        exact Nat.le_refl _
    refine ⟨i,rfl,by omega,?_,?_⟩
    · change Needed (index c (c+word i)) i
      rw [index_eq _ _ (by omega)]
      unfold Needed
      omega
    · change ∀ j, Needed (index c (advance (c+word i) 0 (n+1))) j → Needed (index c (c+word i)) j ∧ _
      rw [index_eq _ _ (by omega)]
      intro j hj
      refine ⟨?_,?_,fun ne => (ne rfl).elim⟩ <;> unfold Needed at * <;> omega
  · rw [Span, if_neg hd] at h
    obtain ⟨lower,i,lo,room,rfl⟩ := h
    rw [Nat.succ_mul] at room
    refine ⟨i,rfl,by omega,?_,?_⟩
    · rw [index_eq _ _ (by omega)]
      unfold Needed
      omega
    · rw [advance, if_neg hd,
        show c+word i+d = c+word (i+d.toNat) by simp [word,BitVec.ofNat_add,BitVec.add_assoc],
        index_eq _ _ (by omega),index_eq _ _ (by omega)]
      unfold Needed
      intro j hj
      refine ⟨?_,?_,fun _ => ?_⟩ <;> omega

end Libp2p.ShellClose
