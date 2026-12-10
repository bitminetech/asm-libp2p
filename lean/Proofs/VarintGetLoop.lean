import Models.VarintGet
import Proofs.VarintGetReference

namespace Libp2p.VarintGet

theorem lowGroup_eq (b : UInt8) : lowGroup b = BitVec.ofNat 64 (b.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lowGroup, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_and, BitVec.toNat_setWidth,
    UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  have low := b.toBitVec.isLt
  rw [UInt8.toNat_toBitVec] at low
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b.toNat % 128 < 2 ^ 64)]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 7

theorem pad_scaled (b : UInt8) (index length item : Nat) (value : Word) :
    decoded (index + 1) (addGroup b index value) (.complete item length) =
      decoded index value (padGroup b (.complete item length)) := by
  simp only [decoded, addGroup, lowGroup_eq, padGroup]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod]
    rw [show 7 * (index + 1) = 7 * index + 7 by omega, Nat.pow_add]
    have same : value.toNat + (b.toNat % 128 * 2 ^ (7 * index)) + item * (2 ^ (7 * index) * 2 ^ 7) =
        value.toNat + (b.toNat % 128 + 128 * item) * 2 ^ (7 * index) := by
      simp only [Nat.add_mul, Nat.mul_assoc, show 2 ^ 7 = 128 by decide]
      ac_rfl
    rw [same]
  · exact congrArg (BitVec.ofNat 64) (by omega)

theorem loop_decoded (slots index : Nat) (acc : Word) (input : List UInt8) :
    loop slots index acc input = decoded index acc (scan slots input) := by
  induction slots generalizing input index acc with
  | zero =>
    cases input with
    | nil => rfl
    | cons b rest =>
      simp only [loop, scan]
      split
      · simp [decoded]
      · split <;> rfl
  | succ slots ih =>
    cases input with
    | nil => rfl
    | cons b rest =>
      simp only [loop, scan]
      split
      · simp [addGroup, lowGroup_eq, decoded, Nat.mod_eq_of_lt ‹b.toNat < 128›]
      · rw [ih]
        cases result : scan slots rest with
        | complete item count => exact pad_scaled b index count item acc
        | truncated => rfl
        | malformed => rfl

theorem reads_le (slots : Nat) (input : List UInt8) :
    reads slots input ≤ input.length ∧ reads slots input ≤ slots + 1 := by
  induction slots generalizing input with
  | zero => cases input <;> simp [reads]
  | succ slots ih =>
    cases input with
    | nil => simp [reads]
    | cons b rest =>
      have shorter := ih rest
      simp only [reads, List.length_cons]
      split <;> omega

theorem loop_reference (input : List UInt8) :
    loop 9 0 0 input = ((reference input).words.1.toBitVec, (reference input).words.2.toBitVec) := by
  rw [loop_decoded, scan_eq_reference]
  cases reference input <;> simp [decoded, Result.words]
  constructor <;> apply BitVec.eq_of_toNat_eq <;> simp

theorem staged_length (input : List UInt8) :
    (staged input).length = min 10 input.length := by
  simp [staged]

/-- The caller's modular subtraction is the natural extent of an ordered cursor pair. -/
theorem cursor_extent (first stop : Word) (ordered : first.toNat ≤ stop.toNat) :
    (stop - first).toNat = stop.toNat - first.toNat := by
  have firstFits := first.isLt
  have stopFits := stop.isLt
  rw [BitVec.toNat_sub]
  have same : 2^64 - first.toNat + stop.toNat =
      (stop.toNat - first.toNat) + 2^64 := by omega
  rw [same, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Any byte selected by staging is inside the caller's original half-open slice. -/
theorem staged_address (first stop : Word) (index : Nat)
    (ordered : first.toNat ≤ stop.toNat)
    (inside : index < min 10 (stop - first).toNat) :
    (first + BitVec.ofNat 64 index).toNat = first.toNat + index ∧
      first.toNat + index < stop.toNat := by
  rw [cursor_extent first stop ordered] at inside
  have stopFits := stop.isLt
  have exact : first.toNat + index < stop.toNat := by omega
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : index < 2^64),
      Nat.mod_eq_of_lt (by omega : first.toNat + index < 2^64)]
  · exact exact

theorem stagedLoop_eq_loop (slots index : Nat) (acc : Word) (input : List UInt8) :
    stagedLoop slots index acc input.length (input.take (slots + 1)) =
      loop slots index acc input := by
  induction slots generalizing index acc input with
  | zero =>
    cases input with
    | nil => rfl
    | cons b rest =>
      cases rest <;> simp [stagedLoop, loop]
  | succ slots ih =>
    cases input with
    | nil => rfl
    | cons b rest =>
      simp only [List.length_cons, Nat.add_sub_cancel, List.take_succ_cons,
        stagedLoop, loop]
      split
      · rfl
      · exact ih _ _ _

theorem staged_reference (input : List UInt8) :
    stagedLoop 9 0 0 input.length (staged input) =
      ((reference input).words.1.toBitVec, (reference input).words.2.toBitVec) := by
  rw [staged, stagedLoop_eq_loop, loop_reference]

end Libp2p.VarintGet
