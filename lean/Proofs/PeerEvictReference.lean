import Reference.PeerEvict

namespace Libp2p.PeerEvict

theorem winner_last (q : Request) : winner q q.count = none := by
  simp [winner,earliest]

theorem winner_step (q : Request) {i : Nat} (lt : i < q.count) :
    winner q i =
      if retained q i ∧ (q.entry i).expires ≤ expiry q (winner q (i+1))
      then some i else winner q (i+1) := by
  unfold winner
  rw [show q.count - i = q.count - (i+1) + 1 by omega, earliest]

theorem optimal (q : Request) (i : Nat) : Best q i (winner q i) := by
  by_cases lt : i < q.count
  · have tail := optimal q (i+1)
    rw [winner_step q lt]
    cases h : winner q (i+1) with
    | none =>
      rw [h] at tail
      simp only [Best] at tail
      simp only [expiry]
      split <;> rw [Best]
      · rename_i take
        refine ⟨Nat.le_refl _,lt,take.1,?_⟩
        intro j lo hi r
        by_cases e : j = i
        · subst j; exact ⟨by bv_omega,fun _ => Nat.le_refl _⟩
        · exact (tail j (by omega) hi r).elim
      · rename_i skip
        intro j lo hi r
        by_cases e : j = i
        · subst j
          exact skip ⟨r,by bv_omega⟩
        exact tail j (by omega) hi r
    | some k =>
      rw [h] at tail
      simp only [Best] at tail
      simp only [expiry]
      obtain ⟨kl,kh,kr,rest⟩ := tail
      split <;> rw [Best]
      · rename_i take
        refine ⟨Nat.le_refl _,lt,take.1,?_⟩
        intro j lo hi r
        refine ⟨?_,fun _ => lo⟩
        by_cases e : j = i
        · subst j; bv_omega
        · have hj := (rest j (by omega) hi r).1
          have hle := take.2
          bv_omega
      · rename_i skip
        refine ⟨by omega,kh,kr,?_⟩
        intro j lo hi r
        by_cases e : j = i
        · subst j
          have worse : ¬ (q.entry i).expires ≤ (q.entry k).expires := fun l => skip ⟨r,l⟩
          exact ⟨by bv_omega,by intros; bv_omega⟩
        exact rest j (by omega) hi r
  · have z : winner q i = none := by
      unfold winner
      rw [Nat.sub_eq_zero_of_le (by omega)]
      rfl
    rw [z,Best]
    intro j lo hi
    omega
termination_by q.count - i

theorem number_bound {q : Request} (h : Valid q) (i : Nat) :
    (number (winner q i) = 0#64 ↔ winner q i = none) := by
  have best := optimal q i
  cases w : winner q i with
  | none => simp [number]
  | some j =>
    rw [w,Best] at best
    have bound := h.2
    unfold PeerAt.maxPeers at bound
    simp only [number,reduceCtorEq,iff_false]
    intro zero
    have eq := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat] at eq
    omega

theorem peer_equation (p : Word) (i : Nat) :
    peer p i = p + BitVec.ofNat 64 i * 184#64 := by
  simp [peer,PeerAt.peerStride,BitVec.ofNat_mul]

theorem row_equation (p : Word) (q : Request) (i : Nat) :
    topicRow p q i = p + ((BitVec.ofNat 64 q.row.count * BitVec.ofNat 64 i) <<< 3) := by
  simp only [topicRow,BitVec.ofNat_mul,BitVec.shiftLeft_eq_mul_twoPow]
  rfl

end Libp2p.PeerEvict
