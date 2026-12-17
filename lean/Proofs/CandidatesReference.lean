import Requirements.Candidates

namespace Libp2p.Candidates
open SortScore (ordered rank)
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private def ordinal (bad n : Nat) : Nat :=
  if n < 9223372036854775808 then
    if 9218868437227405312 < n then bad else (n + 9223372036854775808) % 18446744073709551616
  else if 18442240474082181120 < n then bad else (18446744073709551616 - n) % 18446744073709551616

private theorem key_nat (bad x : Word) :
    (key bad x).toNat = ordinal bad.toNat x.toNat := by
  have h : ((0x8000000000000000 : Word).toNat) = 9223372036854775808 := rfl
  have l : ((0x7ff0000000000000 : Word).toNat) = 9218868437227405312 := rfl
  have u : ((0xfff0000000000000 : Word).toNat) = 18442240474082181120 := rfl
  have z : ((0 : Word).toNat) = 0 := rfl
  unfold key SortScore.key ordinal
  simp only [BitVec.lt_def, h, l, u]
  split <;> split
  · rfl
  · rw [BitVec.toNat_add,h]
  · rfl
  · rw [BitVec.toNat_sub,z]
    simp only [Nat.add_zero,Nat.zero_add]

private theorem arithmetic (bad n : Nat) (bound : n < 18446744073709551616) :
    (n % 9223372036854775808 ≤ 9218868437227405312 →
      (ordinal bad n : Int) = 9223372036854775808 +
       (if n < 9223372036854775808 then ((n % 9223372036854775808 : Nat) : Int)
         else -((n % 9223372036854775808 : Nat) : Int)) ∧
      0 < ordinal bad n ∧ ordinal bad n < 18446744073709551615) ∧
    (¬n % 9223372036854775808 ≤ 9218868437227405312 → ordinal bad n = bad) := by
  unfold ordinal
  split <;> split <;> omega

private theorem key_value (bad x : Word) :
    (ordered x → Int.ofNat (key bad x).toNat = 2^63 + rank x ∧
      0 < (key bad x).toNat ∧ (key bad x).toNat < 2^64-1) ∧
    (¬ordered x → (key bad x).toNat = bad.toNat) := by
  rw [key_nat]
  exact arithmetic bad.toNat x.toNat x.isLt

theorem sufficient_key (a b : Word) :
    sufficient a b ↔ key 0 b ≤ key (-1) a := by
  rw [sufficient, BitVec.le_def]
  have fa := key_value (-1) a
  have fb := key_value 0 b
  simp only [Int.ofNat_eq_natCast] at fa fb
  obtain ⟨ha,ua⟩ := fa
  obtain ⟨hb,ub⟩ := fb
  by_cases x : ordered a
  · specialize ha x
    by_cases y : ordered b
    · specialize hb y
      simp only [x,y,true_and]
      omega
    · rw [ub y]
      exact iff_of_true (by simp [y]) (Nat.zero_le _)
  · rw [ua x]
    have : ((-1 : Word).toNat) = 2^64-1 := by decide
    have lt := (key 0 b).isLt
    exact iff_of_true (by simp [x]) (by omega)

theorem ready (r : Row) :
    GsReady.reference r.state r.flags r.stream = 1 ↔
      r.state = 1 ∧ r.flags &&& 2 ≠ 0 ∧ r.stream ≠ -1 := by
  have mask : r.flags &&& 2 = (if r.flags.getLsbD 1 then 2 else 0) := GsReady.flags_mask r.flags
  rw [GsReady.reference,mask]
  cases h : r.flags.getLsbD 1 <;> simp

theorem selected_zero (q : Request) : selected q 0 = [] := rfl

theorem selected_step (q : Request) (i : Nat) :
    selected q (i+1) = if accepts q (q.rows i) then
      selected q i ++ [BitVec.ofNat 32 i] else selected q i := by
  by_cases h : accepts q (q.rows i) <;> simp [selected,List.range_succ,h]

theorem selected_bound (q : Request) (i : Nat) : (selected q i).length ≤ i := by
  simp only [selected,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem word_small {i : Nat} (h : i ≤ 65536) : (word i).toNat = i :=
  Nat.mod_eq_of_lt (by omega)

theorem peer_next (p : Word) (i : Nat) : peer p i + 184 = peer p (i+1) := by
  rw [peer,peer,BitVec.add_assoc,Nat.mul_succ]
  simp only [word,BitVec.ofNat_add]
  <;> rfl

theorem entry_next (t : Word) (q : Request) (i : Nat) :
    entry t q i + word q.stride = entry t q (i+1) := by
  rw [entry,entry,BitVec.add_assoc,Nat.mul_succ]
  simp only [word,BitVec.ofNat_add]
  <;> rfl

end Libp2p.Candidates
