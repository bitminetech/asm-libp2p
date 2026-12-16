import Proofs.ScoreDeliveryX86_64Number
namespace Libp2p.ScoreDelivery.X86_64
open X86 X86.SoftFloat
open BehaviourPenalty.X86_64 (stickyBits)
open BehaviourPenalty.ARM64 (magnitudeNat)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 15000
set_option maxHeartbeats 2000000

private theorem signedZero (a : Word) (hz : zero a = true) :
    a = if a.msb then 0x8000000000000000 else 0 := by
  have eq : magnitude a = 0 := beq_iff_eq.mp hz
  have h := magnitudeNat a
  rw [eq] at h
  have bound := a.isLt
  apply BitVec.eq_of_toNat_eq
  cases k : a.msb
  · have lo := BitVec.msb_eq_false_iff_two_mul_lt.mp k
    change a.toNat = 0
    change 0 = a.toNat % 2^63 at h
    omega
  have hi := BitVec.msb_eq_true_iff_two_mul_ge.mp k
  change a.toNat = 2^63
  change 0 = a.toNat % 2^63 at h
  omega


private theorem same (a b : Word) (s : a.msb = b.msb) (m : magnitude a = magnitude b) : a = b := by
  have h := magnitudeNat a
  rw [m,magnitudeNat] at h
  have aa := a.isLt
  have bb := b.isLt
  apply BitVec.eq_of_toNat_eq
  cases k : b.msb
  · have l := BitVec.msb_eq_false_iff_two_mul_lt.mp (s.trans k)
    have r := BitVec.msb_eq_false_iff_two_mul_lt.mp k
    omega
  have l := BitVec.msb_eq_true_iff_two_mul_ge.mp (s.trans k)
  have r := BitVec.msb_eq_true_iff_two_mul_ge.mp k
  omega

private theorem ordered (a b : Word) (h : fcmp binary64 a b ≠ .unord) :
    (match fcmp binary64 a b with
     | .eq => a ||| b
     | .lt => a
     | _ => b) = minimum .x86_64 a b := by
  have mag (x : Word) : binary64.mag x = magnitude x := rfl
  have sign (x : Word) : binary64.sign x = x.msb := rfl
  have z (x : Word) : binary64.isZero x = zero x := rfl
  simp only [fcmp,modelNan,mag,sign,z,minimum] at h ⊢
  by_cases hn : (nan a || nan b) = true
  ·
    exact False.elim (h (by rw [if_pos hn]))
  simp only [if_neg hn]
  by_cases hz : (zero a && zero b) = true
  · rw [if_pos hz]
    obtain ⟨ax,bx⟩ := Bool.and_eq_true_iff.mp hz
    have va := signedZero a ax
    have vb := signedZero b bx
    cases ea : a.msb <;> cases eb : b.msb <;> rw [ea] at va <;> rw [eb] at vb <;>
      rw [va,vb] <;> decide +kernel
  unfold less
  rw [if_neg hz]
  by_cases s : (a.msb != b.msb) = true
  · simp only [if_pos s]; cases a.msb <;> rfl
  simp only [if_neg s]
  have se : a.msb = b.msb := by simpa using s
  by_cases m : (magnitude a == magnitude b) = true
  · rw [if_pos m]
    have eq := same a b se (beq_iff_eq.mp m)
    subst b
    simp
  rw [if_neg m]
  have ne : magnitude a ≠ magnitude b := by simpa using m
  have ord : magnitude b < magnitude a ↔ ¬ (magnitude a < magnitude b) := by
    change (magnitude b).toNat < (magnitude a).toNat ↔ ¬ (magnitude a).toNat < (magnitude b).toNat
    have diff : (magnitude a).toNat ≠ (magnitude b).toNat := fun q => ne (BitVec.eq_of_toNat_eq q)
    omega
  cases ha : a.msb <;> by_cases lt : magnitude a < magnitude b <;>
    simp [ord,lt]

theorem tie (a b : Word) (h : fcmp binary64 a b = .eq) :
    a ||| b = minimum .x86_64 a b := by
  have x := ordered a b (by rw [h]; decide)
  rw [h] at x
  exact x

theorem strict (a b : Word) (h : fcmp binary64 a b ≠ .unord) (k : fcmp binary64 a b ≠ .eq) :
    fmin binary64 a b = minimum .x86_64 a b := by
  have x := ordered a b h
  unfold fmin
  cases e : fcmp binary64 a b <;> rw [e] at x h k <;> first | contradiction | exact x

theorem control (m : BitVec 32) (f : Exceptions) :
    ((m ||| stickyBits f) >>> 7) = m >>> 7 ∧ mxcsrRC (m ||| stickyBits f) = mxcsrRC m := by
  have clear : stickyBits f >>> 7 = 0 ∧ stickyBits f >>> 13 = 0 := by
    unfold stickyBits
    cases f.invalid <;> cases f.inexact <;> cases f.overflow <;> cases f.denormalOperand <;> decide +kernel
  simp [mxcsrRC,BitVec.ushiftRight_or_distrib,clear.1,clear.2]

end Libp2p.ScoreDelivery.X86_64
