import Proofs.VarintPutRISCV64Replay

namespace Libp2p.VarintPut.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- A sequence of virtual byte writes cannot change a physically disjoint byte. -/
theorem patchBytes_view_outside (p : Placement) (s : Machine) (address query : Address)
    (bytes : List (BitVec 8))
    (apart : ∀ i, i < bytes.length →
      p.physical (address + BitVec.ofNat 64 i) ≠ p.physical query) :
    (p.view (patchBytes p s address bytes)).byteAt query = (p.view s).byteAt query := by
  induction bytes generalizing s address with
  | nil => rfl
  | cons head tail ih =>
    have headApart : p.physical address ≠ p.physical query := by
      simpa using apart 0 (by simp)
    have tailApart : ∀ i, i < tail.length →
        p.physical (address + 1#64 + BitVec.ofNat 64 i) ≠ p.physical query := by
      intro i hi
      have h := apart (i + 1) (by simp; omega)
      rw [BitVec.ofNat_add] at h
      change p.physical (address + (BitVec.ofNat 64 i + 1#64)) ≠ p.physical query at h
      rw [BitVec.add_comm (BitVec.ofNat 64 i) 1#64, ← BitVec.add_assoc] at h
      exact h
    change (p.view (patchBytes p (patchByte s (p.physical address) head) (address + 1#64) tail)).byteAt query = _
    rw [ih _ _ tailApart]
    exact p.view_insert_other s address query head headApart

/-- Every byte in a physically injective output patch has its written value. -/
theorem patchBytes_view_index (p : Placement) (s : Machine) (address : Address)
    (bytes : List (BitVec 8)) (i : Nat) (inside : i < bytes.length)
    (injective : ∀ j k, j < bytes.length → k < bytes.length → j ≠ k →
      p.physical (address + BitVec.ofNat 64 j) ≠ p.physical (address + BitVec.ofNat 64 k)) :
    (p.view (patchBytes p s address bytes)).byteAt (address + BitVec.ofNat 64 i) = bytes[i] := by
  induction bytes generalizing s address i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero =>
      have apart : ∀ j, j < tail.length →
          p.physical (address + 1#64 + BitVec.ofNat 64 j) ≠ p.physical address := by
        intro j hj
        have h := injective (j + 1) 0 (by simp; omega) (by simp) (by omega)
        rw [BitVec.ofNat_add] at h
        simp only [BitVec.add_zero] at h
        change p.physical (address + (BitVec.ofNat 64 j + 1#64)) ≠ p.physical address at h
        rw [BitVec.add_comm (BitVec.ofNat 64 j) 1#64, ← BitVec.add_assoc] at h
        exact h
      simp only [List.getElem_cons_zero, BitVec.add_zero, patchBytes]
      change (p.view (patchBytes p (patchByte s (p.physical address) head) (address + 1#64) tail)).byteAt address = head
      rw [patchBytes_view_outside _ _ _ _ _ apart]
      exact p.view_insert_same s address head
    | succ i =>
      have inTail : i < tail.length := by simpa using inside
      have injTail : ∀ j k, j < tail.length → k < tail.length → j ≠ k →
          p.physical (address + 1#64 + BitVec.ofNat 64 j) ≠ p.physical (address + 1#64 + BitVec.ofNat 64 k) := by
        intro j k hj hk hne
        have h := injective (j + 1) (k + 1) (by simp; omega) (by simp; omega) (by omega)
        simp only [BitVec.ofNat_add] at h
        change p.physical (address + (BitVec.ofNat 64 j + 1#64)) ≠ p.physical (address + (BitVec.ofNat 64 k + 1#64)) at h
        rw [BitVec.add_comm (BitVec.ofNat 64 j) 1#64, BitVec.add_comm (BitVec.ofNat 64 k) 1#64,
          ← BitVec.add_assoc, ← BitVec.add_assoc] at h
        exact h
      have h := ih (patchByte s (p.physical address) head) (address + 1#64) i inTail injTail
      simp only [patchBytes, List.getElem_cons_succ]
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i) 1#64, ← BitVec.add_assoc]
      exact h

/-- A word patch cannot alter a virtual byte outside its eight physical cells. -/
theorem patchWord_view_outside (p : Placement) (s : Machine) (physical value query : Address)
    (apart : ∀ i, i < 8 → physical + BitVec.ofNat 64 i ≠ p.physical query) :
    (p.view (patchWord s physical value)).byteAt query = (p.view s).byteAt query := by
  unfold patchWord
  have go (indices : List Nat) (h : ∀ i ∈ indices, physical + BitVec.ofNat 64 i ≠ p.physical query)
      (state : Machine) :
      (p.view (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state)).byteAt query = (p.view state).byteAt query := by
    induction indices generalizing state with
    | nil => rfl
    | cons head tail ih =>
      simp only [List.foldl_cons]
      rw [ih (by intro i hi; exact h i (by simp [hi]))]
      have neq : (physical + BitVec.ofNat 64 head).toNat ≠ (p.physical query).toNat :=
        fun eq => h head (by simp) (BitVec.eq_of_toNat_eq eq)
      change ((state.mem.insert (physical + BitVec.ofNat 64 head).toNat _)[(p.physical query).toNat]?).getD 0 = _
      rw [Std.ExtHashMap.getElem?_insert]
      simp only [beq_iff_eq, if_neg neq]
      rfl
  apply go
  intro i hi
  exact apart i (List.mem_range.mp hi)

end Libp2p.VarintPut.RISCV64
