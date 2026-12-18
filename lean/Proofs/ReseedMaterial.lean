import Models.ReseedMaterial
import Proofs.ReseedPack
import UpstreamSHA.Proofs.ARM64.ImportedZeroPad

namespace Libp2p.Reseed
open Arm64
open Crypto.ARM64.Imported (write64_cells_outside canRead_write64 canWrite_write64 write64_byte)

variable {p a : Word} {n : Nat} {m t : Memory}

theorem cell64 (same : ∀ i : Fin 8, t.cells (a + word i.val) = m.cells (a + word i.val)) :
    t.read64 a = m.read64 a := by
  have h (i : Nat) (hi : i < 8) : t.read8 (a + word i) = m.read8 (a + word i) := by
    simp only [Memory.read8, same ⟨i,hi⟩]
  unfold Memory.read64
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem store_load (m : Memory) (p v : Word) : (m.write64 p v).read64 p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let b : Fin 8 := ⟨i / 8, by omega⟩
  have h := (readByte (m.write64 p v) p b).trans (write64_byte m p v b)
  have h' := congrArg (fun w : BitVec 8 => w.getLsbD (i % 8)) h
  have small : i % 8 < 8 := by omega
  have eq : 8 * b.val + i%8 = i := Nat.div_add_mod i 8
  simpa only [BitVec.getLsbD_extractLsb', small, decide_true, Bool.true_and, eq] using h'

theorem off_tail {k : Nat} (h : Off p (k+8) a) : Off (p + word k) 8 a := by
  unfold Off at *
  have eq : a - (p + word k) = (a - p) - word k := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  omega

theorem fill_frame (v : Nat → Word) (p : Word) (m : Memory) (n : Nat) :
    Unchanged m (fill v p m n) p (8*n) := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h⟩
  | succ n ih =>
    rw [fill, Nat.mul_succ]
    refine ⟨?_, ?_, fun a k h => canRead_write64 _ _ _ a k (ih.read a k h)⟩
    · intro a ha
      rw [write64_cells_outside _ _ _ _ (off_tail ha)]
      exact ih.frame _ (Nat.le_trans (by omega : 8*n ≤ 8*n+8) ha)
    · intro a k
      rw [canWrite_write64, ih.write]

theorem distinct_lane (p : Word) (i n : Nat) (hi : i < n) (hn : n < 16) (j : Fin 8) :
    Off (p + word (8*n)) 8 (p + word (8*i) + word j.val) := by
  have eq : p + word (8*i) + word j.val - (p + word (8*n)) =
      word (8*i+j.val) - word (8*n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm p, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      ← BitVec.add_assoc, BitVec.add_assoc _ p, ← BitVec.sub_eq_add_neg p p, BitVec.sub_self, BitVec.add_zero, BitVec.sub_eq_add_neg]
  unfold Off
  rw [eq, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*i+j.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8*n < 2^64 by omega)]
  omega

theorem filled (v : Nat → Word) (p : Word) (m : Memory) (i n : Nat) (hi : i < n) (hn : n ≤ 11) :
    (fill v p m n).read64 (p + word (8*i)) = v i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fill]
    by_cases eq : i = n
    · subst i
      exact store_load _ _ _
    apply Eq.trans _ (ih (by omega) (by omega))
    exact cell64 fun j => write64_cells_outside _ _ _ _ (distinct_lane p i n (by omega) (by omega) j)

theorem packed_fill (before start : Memory) (p key entropy : Word) :
    Packed before (fill (lane before key entropy) p start 11) p key entropy := by
  have h (i : Nat) (hi : i < 11) := filled (lane before key entropy) p start i 11 hi (by decide)
  refine ⟨?_, h 1 (by decide), h 2 (by decide), ?_, ?_⟩
  · simpa [lane,word] using h 0 (by decide)
  · rintro ⟨i, hi⟩
    interval_cases i
    · exact h 3 (by decide)
    · exact h 4 (by decide)
    · exact h 5 (by decide)
    · exact h 6 (by decide)
  · rintro ⟨i, hi⟩
    interval_cases i
    · exact h 7 (by decide)
    · exact h 8 (by decide)
    · exact h 9 (by decide)
    · exact h 10 (by decide)

end Libp2p.Reseed
