import Models.ShellAcceptPendingPlan

namespace Libp2p.ShellAcceptPending

theorem scanFirst (q : Request) (j n : Nat) : Selected q j n (first q j n) := by
  induction n generalizing j with
  | zero =>
    simp only [first,Selected]
    intros
    omega
  | succ n ih =>
    rw [first]
    split
    · rename_i found
      exact ⟨Nat.le_refl _,by omega,found,by intros;omega⟩
    · rename_i occupied
      have tail := ih (j+1)
      cases h : first q (j+1) n with
      | none =>
        rw [h,Selected] at tail
        intro i lo hi
        by_cases eq : i = j
        · exact eq ▸ occupied
        exact tail i (by omega) (by omega)
      | some slot =>
        rw [h,Selected] at tail
        obtain ⟨l,r,free,early⟩ := tail
        refine ⟨by omega,by omega,free,?_⟩
        intro i lo hi
        by_cases eq : i = j
        · exact eq ▸ occupied
        exact early i (by omega) hi

theorem selection (q : Request) : Reservation q := by
  constructor
  · intro small
    simp [reserve,small]
  · intro fit
    rw [reserve,if_neg (Nat.not_lt.mpr fit)]
    exact scanFirst q 0 16

theorem available {q : Request} {j : Nat} (h : reserve q = some j) :
    56 ≤ q.room ∧ j < 16 ∧ q.slots j = ShellAcceptOne.invalid := by
  have fit : 56 ≤ q.room := by
    apply Nat.le_of_not_gt
    intro small
    rw [(selection q).1 small] at h
    contradiction
  have sel := (selection q).2 fit
  rw [h,Selected] at sel
  exact ⟨fit,sel.2.1,sel.2.2.1⟩

theorem accounting (os : ShellSockaddr.Layout) {q : Request} (valid : Valid q)
    (r : Reply) : Bounds os q r ∧ Effects os q r := by
  have bound := valid.bounded
  unfold Request.cursor at bound
  unfold Bounds Effects reference
  cases sel : reserve q with
  | none => simp [newCount,bound]
  | some j =>
    obtain ⟨space,slot,free⟩ := available sel
    unfold Request.room Request.cursor at space
    by_cases err : failed r
    · simp [newCount,err,bound]
    · simp [newCount,err,slot,free,record,slotValue]
      exact ⟨by omega,by intros; omega⟩

theorem limited (q : Request) : checkedSlots q ≤ 16 := by
  unfold checkedSlots
  split
  · decide
  cases h : reserve q with
  | none => exact Nat.le_refl _
  | some j => exact (available h).2.1

theorem schedule (q : Request) : SameSchedule q := by
  intro p vis
  have same (j n : Nat) (fit : j+n ≤ 16) : first q j n = first p j n := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      rw [first,first,ih (j+1) (by omega)]
      simp only [vis.2 j (by omega)]
  have found : reserve q = reserve p := by
    unfold reserve
    rw [vis.1,same 0 16 (by decide)]
  exact ⟨by unfold checkedSlots; rw [vis.1,found],found⟩

end Libp2p.ShellAcceptPending
