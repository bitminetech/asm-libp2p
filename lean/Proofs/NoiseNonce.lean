import Models.NoiseNonce

namespace Libp2p.NoiseNonce

theorem ofNat_le_byte (n : UInt64) (i : Nat) :
    UInt8.ofNat (n.toNat >>> i) =
      UInt8.ofBitVec ((n.toBitVec >>> i).setWidth 8) := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]

theorem ofNat_le_byte_bits (n : BitVec 64) (i : Nat) :
    UInt8.ofNat (n.toNat >>> i) =
      UInt8.ofBitVec ((n >>> i).setWidth 8) :=
  ofNat_le_byte (UInt64.ofBitVec n) i

set_option linter.unusedSimpArgs false in
theorem words_match_reference (counter : BitVec 64) :
    wordBytes (lowWord counter) ++ wordBytes (highWord counter) =
      (reference (UInt64.ofBitVec counter)).1 := by
  apply Vector.ext
  intro i h₁
  change (wordBytes (lowWord counter) ++ wordBytes (highWord counter))[i] =
    ((nonce (UInt64.ofBitVec counter)) ++ Vector.replicate 4 (0 : UInt8))[i]
  rw [Vector.getElem_append (xs := wordBytes (lowWord counter))
    (ys := wordBytes (highWord counter)) (hi := h₁)]
  rw [Vector.getElem_append (xs := nonce (UInt64.ofBitVec counter))
    (ys := Vector.replicate 4 (0 : UInt8)) (hi := by omega)]
  have split : i < 16 := h₁
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wordBytes, lowWord, highWord, EthLib.Networking.Noise.cipherNonce,
      EthLib.Base.ByteOrder.toLE]
  all_goals
    first | rw [ofNat_le_byte_bits] | rw [show UInt8.ofNat counter.toNat = _ from ofNat_le_byte_bits counter 0] | skip
  all_goals
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro bit fit
    simp (disch := omega) [BitVec.getLsbD_of_ge,
      show ¬ 40 + bit < 32 by omega, show ¬ 48 + bit < 32 by omega, show ¬ 56 + bit < 32 by omega,
      show 40 + bit - 32 = 8 + bit by omega, show 48 + bit - 32 = 16 + bit by omega,
      show 56 + bit - 32 = 24 + bit by omega] <;> omega

end Libp2p.NoiseNonce
