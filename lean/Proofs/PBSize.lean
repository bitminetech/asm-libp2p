import Reference.PBSize
import Proofs.VarintLength
import Std.Tactic.BVDecide

namespace Libp2p.PBSize

open VarintLength

theorem lengthAux_bound (n fuel : Nat) : lengthAux n fuel ≤ fuel := by
  induction fuel generalizing n with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [lengthAux]
    split
    · omega
    · have := ih (n / 128)
      omega

theorem overhead_bound (field length : UInt64) :
    reference (key field) + reference length ≤ 20 := by
  rw [reference_eq_lengthAux, reference_eq_lengthAux]
  exact Nat.add_le_add (lengthAux_bound _ _) (lengthAux_bound _ _)

theorem lengthAux_full (n fuel : Nat) (large : 128 ^ fuel ≤ n) :
    lengthAux n (fuel + 1) = fuel + 1 := by
  induction fuel generalizing n with
  | zero => simp [lengthAux]
  | succ fuel ih =>
    have product : 128 ^ fuel * 128 ≤ n := by simpa [Nat.pow_succ] using large
    have positive : 0 < 128 ^ fuel := Nat.pow_pos (by decide)
    have shift : 128 ^ fuel ≤ n / 128 := by
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 128)).2 product
    have keepGoing : ¬n < 128 := by omega
    rw [lengthAux, if_neg keepGoing, ih _ shift]
    omega

theorem ten_bytes (n : Nat) (large : 2^63 ≤ n) : lengthAux n 10 = 10 :=
  lengthAux_full n 9 large

/-- The legacy helper's omitted wire bits do not change the number of groups. -/
theorem lengthAux_key_without_wire (n fuel : Nat) (aligned : n % 8 = 0) :
    lengthAux (n + 2) fuel = lengthAux n fuel := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    have sameGuard : n + 2 < 128 ↔ n < 128 := by omega
    have sameShift : (n + 2) / 128 = n / 128 := by omega
    simp only [lengthAux, sameGuard, sameShift]

theorem key_toNat (field : UInt64) :
    (key field).toNat = (field.toNat * 8) % 2^64 + 2 := by
  change (field.toNat * 8 + 2) % 2^64 = (field.toNat * 8) % 2^64 + 2
  omega

theorem legacy_key_length (field : UInt64) :
    reference (key field) = reference (UInt64.ofNat (field.toNat * 8)) := by
  rw [reference_eq_lengthAux, reference_eq_lengthAux, key_toNat]
  change lengthAux ((field.toNat * 8) % 2^64 + 2) 10 =
    lengthAux ((field.toNat * 8) % 2^64) 10
  exact lengthAux_key_without_wire _ _ (by omega)

/-- The scalar adapter's subtraction preserves the encoded length and avoids
    crossing a word boundary in its checked call. -/
theorem adapter_large (field length : UInt64) (large : 2^64 - 21 < length.toNat) :
    let reduced := UInt64.ofNat (length.toNat - 128)
    size field reduced < 2^64 ∧ size field reduced + 128 = size field length := by
  dsimp
  rw [size_eq_varint_lengths, size_eq_varint_lengths]
  have bounded := length.toNat_lt
  change length.toNat < 2^64 at bounded
  have reducedNat : (UInt64.ofNat (length.toNat - 128)).toNat = length.toNat - 128 := by
    change (length.toNat - 128) % 2^64 = length.toNat - 128
    exact Nat.mod_eq_of_lt (by omega)
  have equal : reference (UInt64.ofNat (length.toNat - 128)) = reference length := by
    rw [reference_eq_lengthAux, reference_eq_lengthAux, reducedNat, ten_bytes _ (by omega),
      ten_bytes _ (by omega)]
  have fit := overhead_bound field length
  rw [equal, reducedNat]
  omega

theorem adapter_small (field length : UInt64) (small : length.toNat ≤ 2^64 - 21) :
    size field length < 2^64 := by
  rw [size_eq_varint_lengths]
  have := overhead_bound field length
  omega

theorem key_word (field : BitVec 64) :
    (field <<< 3) ||| 2 = (key (UInt64.ofNat field.toNat)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft]
  change ((field.toNat <<< 3) % 2^64) ||| (2 % 2^64) =
    ((field.toNat % 2^64) * 8 + 2) % 2^64
  rw [← Nat.or_mod_two_pow, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2^3),
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt field.isLt]

def sizeStatus (field length : UInt64) : BitVec 64 :=
  match result field length with | some _ => 0 | none => 5

theorem pack_output (field length : UInt64) (overhead : BitVec 64)
    (count : overhead = BitVec.ofNat 64 (reference (key field) + reference length)) :
    (2^64 ≤ length.toNat + overhead.toNat ↔ ¬size field length < 2^64) ∧
    length.toBitVec + overhead = (UInt64.ofNat (size field length)).toBitVec := by
  have small := overhead_bound field length
  have countNat : overhead.toNat = reference (key field) + reference length := by
    rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · rw [countNat, size_eq_varint_lengths]
    omega
  · rw [count, size_eq_varint_lengths]
    have convert : length.toBitVec = BitVec.ofNat 64 length.toNat := by
      change length.toBitVec = BitVec.ofNat 64 length.toBitVec.toNat
      simp
    rw [convert, ← BitVec.ofNat_add, Nat.add_comm]
    rfl

end Libp2p.PBSize
