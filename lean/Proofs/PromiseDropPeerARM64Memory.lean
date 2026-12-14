import Proofs.PromiseDropPeerARM64Execution
import Requirements.PromiseDropPeerARM64Equal

namespace Libp2p.PromiseDropPeer.ARM64
open Arm64
open VarintLength.ARM64 (write64_outside write8_perm read64_write64_disjoint read64_after_write64)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem record_zero (p : Word) : record p 0 = p := by simp [record]

theorem shift_row (p : Word) (n : Nat) : record (p + 56) n = record p (n + 1) := by
  rw [record_succ]
  simp only [record, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm _ _

theorem sweep_frame (source m : Memory) (key cursor a : Word) (n : Nat)
    (apart : ∀ i < n, ∀ j : Fin 8, a ≠ record cursor i + BitVec.ofNat 64 j.val) :
    (sweep source key cursor n m).cells a = m.cells a := by
  induction n generalizing cursor m with
  | zero => rfl
  | succ n ih =>
    have h := apart 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    rw [sweep, show BitVec.ofNat 64 recordBytes = 56 by rfl, ih _ _ (fun i hi j => by rw [shift_row]; exact apart _ (Nat.succ_lt_succ hi) j)]
    split
    · exact write64_outside _ _ _ _ h
    · rfl

theorem sweep_perm (source m : Memory) (key cursor a : Word) (n : Nat) :
    (sweep source key cursor n m).perm a = m.perm a := by
  induction n generalizing cursor m with
  | zero => rfl
  | succ n ih =>
    rw [sweep, ih]
    split
    · simp only [Memory.write64, write8_perm]
    · rfl

theorem sweep_read (source m : Memory) (key cursor a : Word) (n : Nat)
    (apart : ∀ i < n, ∀ j k : Fin 8,
      a + BitVec.ofNat 64 j.val ≠ record cursor i + BitVec.ofNat 64 k.val) :
    (sweep source key cursor n m).read64 a = m.read64 a := by
  induction n generalizing cursor m with
  | zero => rfl
  | succ n ih =>
    have h := apart 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    rw [sweep, show BitVec.ofNat 64 recordBytes = 56 by rfl, ih _ _ (fun i hi j k => by rw [shift_row]; exact apart _ (Nat.succ_lt_succ hi) j k)]
    split
    · exact read64_write64_disjoint _ _ _ _ h
    · rfl

theorem sweep_correct (source m : Memory) (key cursor : Word) (n : Nat)
    (apart : RowsApart cursor n) (same : RowsSame source m cursor n) :
    ∀ i < n, (sweep source key cursor n m).read64 (record cursor i) =
      afterDeparture key (source.read64 (record cursor i)) := by
  induction n generalizing cursor m with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have spaced (j : Nat) (hj : j < n) (a b : Fin 8) :
        record (cursor + 56) j + BitVec.ofNat 64 a.val ≠ cursor + BitVec.ofNat 64 b.val := by
      have h := apart 0 (j + 1) (by omega) (by omega) a b
      rw [record_zero] at h
      rwa [shift_row]
    rw [sweep]
    change (sweep source key (cursor + 56) n _).read64 _ = _
    cases i with
    | zero =>
      have h := same 0 (Nat.zero_lt_succ _)
      rw [record_zero] at h ⊢
      rw [sweep_read _ _ _ _ _ _ (fun j hj a b => (spaced j hj b a).symm), afterDeparture]
      split
      · exact read64_after_write64 _ _ _
      · exact h
    | succ i =>
      rw [← shift_row]
      apply ih _ _ _ _ i (Nat.lt_of_succ_lt_succ hi)
      · intro l r h b a k
        rw [shift_row,shift_row]
        exact apart _ _ (Nat.succ_lt_succ h) (Nat.succ_lt_succ b) a k
      · intro j hj
        have h := same _ (Nat.succ_lt_succ hj)
        rw [← shift_row] at h
        split
        · exact (read64_write64_disjoint _ _ _ _ (spaced j hj)).trans h
        · exact h

theorem scan_access (source : Memory) (base key cursor : Word) (n : Nat)
    (s : State) (o : Nat) (valid : ∀ j < n, Row s o (record cursor j)) :
    ∀ ev ∈ scanTrace source base key cursor n, ∀ a ∈ ev.2, Allowed s o a := by
  induction n generalizing cursor with
  | zero => simp [scanTrace,event]
  | succ n ih =>
    have here := valid 0 (Nat.zero_lt_succ _)
    rw [record_zero] at here
    have next := ih (cursor + 56) (fun j hj => by rw [shift_row]; exact valid _ (Nat.succ_lt_succ hj))
    intro ev member a h
    simp only [scanTrace,List.mem_append] at member
    rcases member with ((first | hit) | advance) | later
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at first
      rcases first with rfl|rfl|rfl|rfl <;> simp [event] at h
      subst a
      exact ⟨rfl,.inr (.inr here)⟩
    · split at hit <;> simp at hit
      subst ev
      simp [event] at h
      subst a
      exact ⟨rfl,here⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at advance
      rcases advance with rfl|rfl|rfl <;> simp [event] at h
    · exact next ev later _ h

theorem scan_agrees (m l : Memory) (base k v cursor : Word) (n : Nat)
    (same : ∀ i < n, m.read64 (record cursor i) = k ↔ l.read64 (record cursor i) = v) :
    scanTrace m base k cursor n = scanTrace l base v cursor n := by
  induction n generalizing cursor with
  | zero => rfl
  | succ n ih =>
    have h := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    have next := ih (cursor + 56) (fun i hi => by rw [shift_row]; exact same _ (Nat.succ_lt_succ hi))
    rw [scanTrace,scanTrace]
    simp only [h,show BitVec.ofNat 64 recordBytes = 56 by rfl,next]

end Libp2p.PromiseDropPeer.ARM64
