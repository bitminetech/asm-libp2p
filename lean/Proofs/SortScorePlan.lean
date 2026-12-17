import Requirements.SortScorePlan
import Proofs.SortScoreReference

namespace Libp2p.SortScore

private theorem inner (q : Request) (i : Nat) (hi : i < q.input.length)
    (x hole : Peer) (l r : List Peer) (fit : l.length ≤ i)
    (members : ∀ y ∈ l, y ∈ q.input) (tags : List Tag)
    (after : Plan q (.outer (i+1)) ((insert q.score x l).reverse ++ r) tags) :
    ∃ ts, Plan q (.inner i l.length x) (l.reverse ++ hole :: r) ts ∧
      ts.length ≤ tags.length + l.length + 2 := by
  induction l generalizing hole r with
  | nil =>
    refine ⟨.first :: .put 0 :: tags, .next .first (.next (.put (by omega) hi) ?_), ?_⟩
    · simpa [insert] using after
    · simp
  | cons y l ih =>
    simp only [List.length_cons] at fit
    have bound : l.length+1 < q.input.length := by omega
    have hy := members y (by simp)
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    have read : (l.reverse ++ y :: hole :: r)[l.length]? = some y := by
      simp
    have update (z : Peer) :
        (l.reverse ++ y :: hole :: r).set (l.length+1) z = l.reverse ++ y :: z :: r := by
      simp
    by_cases cmp : stays (q.score y) (q.score x) = true
    · refine ⟨.keep l.length y :: .put (l.length+1) :: tags,
        .next (.keep bound read hy cmp) (.next (.put bound hi) ?_), ?_⟩
      · rw [update]
        simpa [insert,cmp] using after
      · simp
    · have after' : Plan q (.outer (i+1)) ((insert q.score x l).reverse ++ y :: r) tags := by
        simpa [insert,cmp] using after
      obtain ⟨ts,h,b⟩ := ih y (y::r) (by omega) (fun a ha => members a (by simp [ha])) after'
      refine ⟨.shift l.length y :: ts, .next (.shift bound read hy cmp) ?_, ?_⟩
      · rw [update]
        exact h
      · simp; omega

private theorem outer (q : Request) (v : Valid q) (l r : List Peer)
    (all : (l.reverse ++ r).Perm q.input)
    (goal : (r.foldl (fun acc x => insert q.score x acc) l).reverse = sort q.score q.input) :
    ∃ ts, Plan q (.outer l.length) (l.reverse ++ r) ts ∧
      ts.length ≤ r.length * (q.input.length+3) := by
  have len := all.length_eq
  simp only [List.length_append,List.length_reverse] at len
  induction r generalizing l with
  | nil =>
    simp only [List.foldl_nil] at goal
    simp only [List.append_nil,List.length_nil] at *
    refine ⟨[],.done (by omega) (by have := v.capacity; omega) ?_,by simp⟩
    rw [goal]
    exact sorted q
  | cons x r ih =>
    simp only [List.length_cons] at len
    have hit : x ∈ q.input := all.mem_iff.mp (by simp)
    have members : ∀ y ∈ l, y ∈ q.input := fun y hy => all.mem_iff.mp (by simp [hy])
    have next : ((insert q.score x l).reverse ++ r).Perm q.input := by
      have h := (List.reverse_perm (insert q.score x l)).trans
        ((insert_perm q.score x l).trans (List.reverse_perm (x::l)).symm)
      apply List.Perm.trans (h.append_right r)
      simpa using all
    have length := (insert_perm q.score x l).length_eq
    rw [List.length_cons] at length
    obtain ⟨tags,ok,bound⟩ := ih (insert q.score x l) next goal (by omega)
    rw [length] at ok
    obtain ⟨ts,h,b⟩ := inner q l.length (by omega) x x l r (by omega) members tags ok
    refine ⟨.pick l.length x :: ts,.next (.pick (by omega) ?_ hit) h,?_⟩
    · simp
    · rw [List.length_cons,List.length_cons,Nat.succ_mul]
      omega

theorem schedule (q : Request) (v : Valid q) : ∃ ts, Schedule q ts := by
  cases h : q.input with
  | nil =>
    have e : Spec q q.input := by
      have same : sort q.score q.input = q.input := by rw [h]; rfl
      exact same ▸ sorted q
    exact ⟨[],.done (by simp [h]) (by decide) e,by simp⟩
  | cons x xs =>
    obtain ⟨ts,p,b⟩ := outer q v [x] xs (by rw [h]; exact .rfl) (by rw [h]; rfl)
    refine ⟨ts,?_,?_⟩
    · rw [h]
      exact p
    · exact Nat.le_trans b (Nat.mul_le_mul_right _ (by rw [h]; simp))

end Libp2p.SortScore
