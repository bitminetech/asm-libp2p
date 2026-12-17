import Requirements.SortScore

namespace Libp2p.SortScore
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
  unfold key ordinal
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

theorem compare_key (a b : Word) :
    stays a b = true ↔ key (-1) b ≤ key 0 a := by
  rw [stays, decide_eq_true_eq, BitVec.le_def]
  have fa := key_value 0 a
  have fb := key_value (-1) b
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
      have : ((-1 : Word).toNat) = 2^64-1 := by decide
      simp only [y,false_and,and_false,false_iff]
      omega
  · rw [ua x]
    simp only [x,false_and,false_iff]
    have zero : (0 : Word).toNat = 0 := rfl
    by_cases y : ordered b
    · specialize hb y
      omega
    · rw [ub y]
      have : ((-1 : Word).toNat) = 2^64-1 := by decide
      omega

theorem insert_perm (f : Scores) (x : Peer) (ys : List Peer) :
    (insert f x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact .rfl
  | cons y ys ih =>
    rw [insert]
    split
    · exact .rfl
    · exact (ih.cons y).trans (.swap _ _ _)

private theorem insert_sorted (f : Scores) (x : Peer) (ys : List Peer)
    (ox : ordered (f x)) (ok : Numeric f ys)
    (h : ys.Pairwise (fun a b => rank (f a) ≤ rank (f b))) :
    (insert f x ys).Pairwise (fun a b => rank (f a) ≤ rank (f b)) := by
  induction ys with
  | nil => simp [insert]
  | cons y ys ih =>
    have oy := ok y (by simp)
    obtain ⟨lo,tail⟩ := List.pairwise_cons.mp h
    rw [insert]
    split
    next he =>
      have le := (of_decide_eq_true he : ordered (f y) ∧ ordered (f x) ∧ rank (f x) ≤ rank (f y)).2.2
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le
      · exact Int.le_trans le (lo z hz)
    next he =>
      refine List.pairwise_cons.mpr ⟨?_,ih (fun z hz => ok z (List.mem_cons_of_mem y hz)) tail⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm f x ys).mem_iff.mp hz) with rfl | hz
      · simp [stays,oy,ox] at he
        omega
      · exact lo z hz

private theorem insert_filter (f : Scores) (x : Peer) (ys : List Peer) (k : Int) :
    let p := fun y => decide (ordered (f y) ∧ rank (f y) = k)
    (insert f x ys).filter p = (x :: ys).filter p := by
  dsimp only
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [insert]
    split
    · rfl
    next he =>
      rw [List.filter_cons, ih]
      by_cases hx : ordered (f x) ∧ rank (f x) = k
      · have hy : ¬(ordered (f y) ∧ rank (f y) = k) := by
          intro hy
          exact he (decide_eq_true ⟨hy.1,hx.1,Int.le_of_eq (hx.2.trans hy.2.symm)⟩)
        simp [hx,hy]
      · simp [hx,List.filter_cons]

private theorem fold_spec (f : Scores) (acc rest : List Peer) :
    let xs := acc.reverse ++ rest
    let ys := (rest.foldl (fun l x => insert f x l) acc).reverse
    ys.Perm xs ∧ Ties f xs ys ∧
    (Numeric f xs → acc.Pairwise (fun a b => rank (f a) ≤ rank (f b)) →
      ys.Pairwise (fun a b => rank (f b) ≤ rank (f a))) := by
  dsimp only
  induction rest generalizing acc with
  | nil =>
    simp only [List.foldl_nil, List.append_nil]
    exact ⟨.rfl,fun _ => rfl,fun _ h => List.pairwise_reverse.mpr h⟩
  | cons x xs ih =>
    obtain ⟨p,t,s⟩ := ih (insert f x acc)
    have mid : ((insert f x acc).reverse ++ xs).Perm (acc.reverse ++ x :: xs) := by
      have hp := (List.reverse_perm (insert f x acc)).trans ((insert_perm f x acc).trans (List.reverse_perm (x::acc)).symm)
      simpa using hp.append_right xs
    refine ⟨p.trans mid,?_,?_⟩
    · intro k
      rw [List.foldl_cons,t k,List.filter_append,List.filter_reverse,insert_filter]
      rw [← List.filter_reverse]
      simp [List.filter_append,List.filter_cons]; split <;> simp
    · intro ok h
      apply s (fun z hz => ok z (mid.mem_iff.mp hz))
      exact insert_sorted f x acc (ok x (by simp)) (fun y hy => ok y (by simp [hy])) h

theorem sorted (q : Request) : Spec q (sort q.score q.input) := by
  obtain ⟨p,t,s⟩ := fold_spec q.score [] q.input
  exact ⟨rfl,p,t,fun h => s h .nil⟩

end Libp2p.SortScore
