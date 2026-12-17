import Proofs.CandidatesReference

namespace Libp2p.Candidates

theorem cellApart (p : Word) {q : Request} (v : Valid q)
    {k l : Nat} (hk : k < q.count) (hl : l < q.count)
    (ne : k ≠ l) (i j : Fin 4) :
    cell p k + word i.val ≠ cell p l + word j.val := by
  unfold cell word
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  have := v.capacity
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem indexOffset (i : Nat) : word i * 4 = word (4*i) := by
  rw [Nat.mul_comm,word,BitVec.ofNat_mul]
  rfl

theorem succWord (i : Nat) : word (i+1) = word i + 1 := by
  exact BitVec.ofNat_add _ _

theorem word_lt {i j : Nat} (h : i < j) (b : j ≤ 65536) : word i < word j := by
  rw [word,BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact h

end Libp2p.Candidates
