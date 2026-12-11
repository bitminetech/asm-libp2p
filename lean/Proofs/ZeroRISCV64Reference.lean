import Proofs.ZeroRISCV64Call
import Proofs.CopyRISCV64Reference
import Proofs.VarintPutRISCV64Output

namespace Libp2p.Zero.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (memoryView memoryView_congr IsolatedWrites addr_offset_nat advanceAddress)
open Libp2p.VarintPut.RISCV64 (patchWord patchByte patchWord_view_outside patchWord_view_index)

private theorem byteSnapshot {p : Placement} {s : Machine} {dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : output.Contains dst) :
    memoryView p (patchByte s (p.physical dst) 0) = overwrite (memoryView p s) dst.toNat 1 := by
  funext a
  by_cases here : a = dst.toNat
  · subst a
    rw [Libp2p.Copy.RISCV64.memoryView_address, overwrite, if_pos (by omega)]
    exact congrArg UInt8.ofBitVec (p.view_insert_same s dst 0)
  · rw [overwrite, if_neg (by omega : ¬ (dst.toNat ≤ a ∧ a < dst.toNat + 1))]
    by_cases fit : a < 2^64
    · let q := BitVec.ofNat 64 a
      have distinct : p.physical dst ≠ p.physical q := by
        intro eq
        have same := congrArg BitVec.toNat (isolated dst q inside eq)
        exact here ((Nat.mod_eq_of_lt fit).symm.trans same.symm)
      simp only [memoryView, if_pos fit]
      exact congrArg UInt8.ofBitVec (p.view_insert_other s dst q 0 distinct)
    · simp only [memoryView, if_neg fit]

private theorem wordSnapshot {p : Placement} {s : Machine} {dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : Span output dst 8)
    (fit : dst.toNat + 8 ≤ 2^64)
    (contiguous : ∀ i < 8, p.physical (dst + BitVec.ofNat 64 i) = p.physical dst + BitVec.ofNat 64 i) :
    memoryView p (patchWord s (p.physical dst) 0) = overwrite (memoryView p s) dst.toNat 8 := by
  funext a
  unfold overwrite
  split
  · rename_i hit
    let i := a - dst.toNat
    have small : i < 8 := by dsimp [i]; omega
    have address : a = (dst + BitVec.ofNat 64 i).toNat := by
      rw [addr_offset_nat (by dsimp [i]; omega)]
      dsimp [i]
      omega
    rw [address, Libp2p.Copy.RISCV64.memoryView_address, patchWord_view_index _ _ _ _ _ i small (contiguous i small)]
    simp
  · rename_i hit
    by_cases bounded : a < 2^64
    · let q := BitVec.ofNat 64 a
      have other (i : Nat) (hi : i < 8) : p.physical dst + BitVec.ofNat 64 i ≠ p.physical q := by
        rw [← contiguous i hi]
        intro same
        have eq := congrArg BitVec.toNat (isolated _ _ (inside i hi) same)
        rw [addr_offset_nat (by omega)] at eq
        change dst.toNat + i = a % 2^64 at eq
        rw [Nat.mod_eq_of_lt bounded] at eq
        exact hit (by omega)
      simp only [memoryView, if_pos bounded]
      exact congrArg UInt8.ofBitVec (patchWord_view_outside _ _ _ _ _ other)
    · simp only [memoryView, if_neg bounded]

set_option maxHeartbeats 1500000 in
theorem stores_ref {p : Placement} {s t : Machine} {base dst : Address} {inputs : List Region}
    {output : Region} {wide : Bool} (n : Nat)
    (boundary : Boundary p s base inputs output)
    (isolated : IsolatedWrites p output)
    (fit : dst.toNat + width wide * n ≤ 2^64)
    (writable : Writable wide output dst n) :
    memoryView p (storeMany p wide n dst t) = overwrite (memoryView p t) dst.toNat (width wide * n) := by
  induction n generalizing dst t with
  | zero =>
    funext a
    simp [storeMany, overwrite] <;> omega
  | succ n ih =>
    have oneRoom := writable 0 (Nat.zero_lt_succ n)
    simp only [Nat.mul_zero, BitVec.add_zero] at oneRoom
    have oneFit : dst.toNat + width wide ≤ 2^64 := by rw [Nat.mul_succ] at fit; omega
    have one : memoryView p (storeMem p wide dst t) = overwrite (memoryView p t) dst.toNat (width wide) := by
      cases wide
      · exact byteSnapshot isolated (by simpa using oneRoom.1 0 (by decide))
      · change memoryView p (patchWord t (p.physical dst) 0) = overwrite (memoryView p t) dst.toNat 8
        exact wordSnapshot isolated oneRoom.1 oneFit (boundary.contiguousOutput _ oneRoom.1)
    by_cases empty : n = 0
    · subst n
      simpa only [storeMany, Nat.mul_succ, Nat.mul_zero, Nat.zero_add] using one
    · have positive : 0 < width wide * n := Nat.mul_pos (by cases wide <;> decide) (by omega)
      have next : (dst + BitVec.ofNat 64 (width wide)).toNat = dst.toNat + width wide :=
        addr_offset_nat (by rw [Nat.mul_succ] at fit; omega)
      have later : Writable wide output (dst + BitVec.ofNat 64 (width wide)) n := by
        intro i hi
        rw [advanceAddress, Nat.add_comm (width wide), ← Nat.mul_succ]
        exact writable (i + 1) (by omega)
      rw [storeMany, ih (by rw [next]; rw [Nat.mul_succ] at fit; omega) later, one, next,
        overwrite_adjacent, Nat.mul_succ, Nat.add_comm (width wide)]

theorem result_ref {p : Placement} {base dst : Address} {s : Machine} {inputs : List Region}
    {output : Region} (j : WordJob) (boundary : Boundary p s base inputs output)
    (isolated : IsolatedWrites p output) (fit : dst.toNat + j.extent.toNat ≤ 2^64)
    (align : dst.toNat % 8 = 0)
    (full : valid j = true → Span output (dst + j.offset) j.count.toNat) :
    memoryView p (resultMemory p s dst j) = (reference (memoryView p s) dst.toNat j.toJob).2 := by
  unfold resultMemory
  by_cases good : valid j = true
  · have validJob := (valid_iff _).mp good
    have reach := success_range validJob
    change j.offset.toNat + j.count.toNat ≤ j.extent.toNat at reach
    rw [if_pos good]
    by_cases empty : j.count.toNat = 0
    · rw [zero_count _ _ _ empty]
      unfold payloadMem
      simp [empty, storeMany]
    · let start := dst + j.offset
      let n := j.count.toNat
      let words := if wide j.offset then n / 8 else 0
      have startNat : start.toNat = dst.toNat + j.offset.toNat := by
        unfold start
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have cap : 8 * words ≤ n := by dsimp only [words]; split <;> omega
      have writableWords : Writable true output start words := by
        by_cases h : wide j.offset = true
        · simpa only [words, h, if_true] using entryWordRoom (full good) align h
        · intro k hk
          simp [words, h] at hk
      have writableBytes := entryByteRoom (full good) words
      have wordProof := stores_ref (wide := true) words (t := s) boundary isolated
        (dst := start) (by change start.toNat + 8 * words ≤ _; omega) writableWords
      have dstFit : start.toNat + n ≤ 2^64 := by omega
      have referenceEq : (reference (memoryView p s) dst.toNat j.toJob).2 =
          overwrite (memoryView p s) start.toNat n := by
        unfold reference
        rw [if_pos (show j.toJob.offset ≤ j.toJob.extent ∧ j.toJob.count ≤ j.toJob.extent - j.toJob.offset from validJob)]
        rw [startNat]
        rfl
      rw [referenceEq]
      change memoryView p (storeMany p false (n - words * 8)
        (start + BitVec.ofNat 64 (8 * words)) (storeMany p true words start s)) = _
      by_cases tail : n - words * 8 = 0
      · rw [tail, storeMany, wordProof]
        change overwrite (memoryView p s) start.toNat (8 * words) = _
        rw [show 8 * words = n by omega]
      · have byteNat : (start + BitVec.ofNat 64 (8 * words)).toNat = start.toNat + 8 * words :=
          addr_offset_nat (by omega)
        change Writable false output (start + BitVec.ofNat 64 (8 * words)) (n - words * 8) at writableBytes
        have room : (start + BitVec.ofNat 64 (8 * words)).toNat + width false * (n - words * 8) ≤ 2^64 := by
          rw [byteNat]
          change start.toNat + 8 * words + 1 * (n - words * 8) ≤ 2^64
          omega
        rw [stores_ref (t := storeMany p true words start s) (wide := false) (n - words * 8)
          boundary isolated room writableBytes, wordProof, byteNat]
        rw [show width true = 8 from rfl, show width false = 1 from rfl, Nat.one_mul, overwrite_adjacent]
        rw [show 8 * words + (n - words * 8) = n by omega]
  · rw [if_neg good]
    have rejected : ¬ (j.toJob.offset ≤ j.toJob.extent ∧ j.toJob.count ≤ j.toJob.extent - j.toJob.offset) :=
      fun h => good ((valid_iff _).mpr h)
    simp [reference, rejected]

end Libp2p.Zero.RISCV64
