import Models.PromiseDropPeerX86_64Contract
import Proofs.VarintLengthX86_64
import X86.Effects

namespace Libp2p.PromiseDropPeer.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.VarintLength.X86_64 (writeN_outside)

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬VarintPut.X86_64.Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

theorem write64_outside (m : Mem) (p a v : Val)
    (outside : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.writeSize .q p v).read a = m.read a :=
  patchOutside m p v a (by rintro ⟨i,h,eq⟩;exact outside ⟨i,h⟩ eq)

theorem read64_write64_disjoint (m : Mem) (p q v : Val)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.writeSize .q q v).readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  exact fun i hi => write64_outside _ _ _ _ (apart ⟨i,hi⟩)

def RowsSame (original current : Mem) (cursor : Word) (n : Nat) : Prop :=
  ∀ row < n, current.readSize .q (record cursor row) = original.readSize .q (record cursor row)

def RowsApart (cursor : Word) (n : Nat) : Prop :=
  ∀ left right, left < right → right < n → ∀ j k : Fin 8,
    record cursor right + BitVec.ofNat 64 j.val ≠ record cursor left + BitVec.ofNat 64 k.val

theorem capacitySeparation (cursor : Word) : RowsApart cursor capacity := by
  intro left right ordered bound j k equality
  have offsets : BitVec.ofNat 64 (right * recordBytes + j.val) =
      BitVec.ofNat 64 (left * recordBytes + k.val) := by
    simp only [record, BitVec.add_assoc, ← BitVec.ofNat_add] at equality
    have rotation (x : Word) : cursor + x - cursor = x := by
      rw [BitVec.add_comm cursor, BitVec.add_sub_cancel]
    simpa only [rotation] using congrArg (fun x : Word => x - cursor) equality
  have offsetBound : right * recordBytes + j.val < 2^64 := by
    have hj := j.isLt
    unfold recordBytes capacity at *
    omega
  have leftBound : left * recordBytes + k.val < 2^64 := by
    have hk := k.isLt
    unfold recordBytes capacity at *
    omega
  have equalNaturals := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound, Nat.mod_eq_of_lt leftBound] at equalNaturals
  have apart := separated_fields ordered
  have hk := k.isLt
  unfold recordBytes peerBytes at *
  omega

theorem record_zero (p : Word) : record p 0 = p := by simp [record]

theorem shift_row (p : Word) (n : Nat) : record (p + 56) n = record p (n + 1) := by
  rw [record_succ]
  simp only [record, BitVec.add_assoc]
  congr 1
  exact BitVec.add_comm _ _

theorem sweep_frame (source m : Mem) (key cursor a : Word) (n : Nat)
    (apart : ∀ i < n, ∀ j : Fin 8, a ≠ record cursor i + BitVec.ofNat 64 j.val) :
    (sweep source key cursor n m).read a = m.read a := by
  induction n generalizing cursor m with
  | zero => rfl
  | succ n ih =>
    have h := apart 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    rw [sweep, ih _ _ (fun i hi j => by rw [shift_row]; exact apart _ (Nat.succ_lt_succ hi) j)]
    split
    · exact write64_outside _ _ _ _ h
    · rfl

theorem sweep_read (source m : Mem) (key cursor a : Word) (n : Nat)
    (apart : ∀ i < n, ∀ j k : Fin 8,
      a + BitVec.ofNat 64 j.val ≠ record cursor i + BitVec.ofNat 64 k.val) :
    (sweep source key cursor n m).readSize .q a = m.readSize .q a := by
  induction n generalizing cursor m with
  | zero => rfl
  | succ n ih =>
    have h := apart 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    rw [sweep, ih _ _ (fun i hi j k => by rw [shift_row]; exact apart _ (Nat.succ_lt_succ hi) j k)]
    split
    · exact read64_write64_disjoint _ _ _ _ h
    · rfl

theorem sweep_correct (source m : Mem) (key cursor : Word) (n : Nat)
    (apart : RowsApart cursor n) (same : RowsSame source m cursor n) :
    ∀ i < n, (sweep source key cursor n m).readSize .q (record cursor i) =
      afterDeparture key (source.readSize .q (record cursor i)) := by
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
    change (sweep source key (cursor + 56) n _).readSize .q _ = _
    cases i with
    | zero =>
      have h := same 0 (Nat.zero_lt_succ _)
      rw [record_zero] at h ⊢
      rw [sweep_read _ _ _ _ _ _ (fun j hj a b => (spaced j hj b a).symm), afterDeparture]
      split
      · rw [readSize_writeSize_q]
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

theorem scan_agrees (m l : Mem) (base stack k v cursor : Word) (n : Nat)
    (same : ∀ i < n, m.readSize .q (record cursor i) = k ↔ l.readSize .q (record cursor i) = v) :
    scanTrace m base stack k cursor n = scanTrace l base stack v cursor n := by
  induction n generalizing cursor with
  | zero => rfl
  | succ n ih =>
    have h := same 0 (Nat.zero_lt_succ _)
    rw [record_zero] at h
    have eq : (m.readSize .q cursor == k) = (l.readSize .q cursor == v) :=
      Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using h)
    rw [scanTrace,scanTrace,eq,ih _ (fun i hi => by rw [shift_row]; exact same _ (Nat.succ_lt_succ hi))]

end Libp2p.PromiseDropPeer.X86_64
