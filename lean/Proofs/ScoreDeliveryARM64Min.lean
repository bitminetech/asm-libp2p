import Proofs.ScoreDeliveryARM64Number
namespace Libp2p.ScoreDelivery.ARM64

open Arm64
open BehaviourPenalty.ARM64 (tag tagEq magnitudeNat)
set_option maxRecDepth 32000
set_option maxHeartbeats 120000

private def special (x y : Word) (a b : Option Bool) : Option (Word × BitVec 32) :=
  match a,b with
  | some true,_ => some (quiet x,fpsrIOC)
  | _,some true => some (quiet y,fpsrIOC)
  | some false,_ => some (x,0)
  | _,some false => some (y,0)
  | _,_ => none

private theorem nanResult (a b : Word) :
    processNaNs2 fpFormat64 a b =
      special a b (if nan a then some (signaling a) else none) (if nan b then some (signaling b) else none) := by
  rw [← tagEq,← tagEq]
  unfold processNaNs2
  generalize fpFormat64.unpackFp a = u
  generalize fpFormat64.unpackFp b = v
  cases u with
  | nan f =>
    cases f <;> cases v <;> first | rfl | (rename_i g; cases g <;> rfl)
  | _ =>
    cases v <;> first | rfl | (rename_i g; cases g <;> rfl)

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

private theorem ordered (a b : Word) (ha : nan a = false) (hb : nan b = false) :
    (if fpIsZero fpFormat64 a && fpIsZero fpFormat64 b then
        BitVec.ofNat fpFormat64.width (fpFormat64.packZero (a.msb || b.msb))
     else if fpLt fpFormat64 a b then a else b) = (if less a b then a else b) := by
  by_cases hz : zero a && zero b
  · obtain ⟨ax,bx⟩ := Bool.and_eq_true_iff.mp hz
    have va := signedZero a ax
    have vb := signedZero b bx
    cases ea : a.msb <;> cases eb : b.msb <;> rw [ea] at va <;> rw [eb] at vb <;>
      rw [va,vb] <;> decide +kernel
  have az : fpIsZero fpFormat64 a = zero a := rfl
  have bz : fpIsZero fpFormat64 b = zero b := rfl
  have an : fpIsNaN fpFormat64 a = false := ha
  have bn : fpIsNaN fpFormat64 b = false := hb
  have z := Bool.eq_false_iff.mpr hz
  simp only [fpLt,az,bz,an,bn,z,Bool.not_false,Bool.true_and,Bool.false_eq_true,if_false]
  rfl

theorem minValue (a b : Word) :
    fpMinMaxVal fpFormat64 false false a b = minimum .arm64 a b := by
  unfold fpMinMaxVal minimum
  simp only [Bool.false_and,Bool.false_eq_true,if_false]
  erw [nanResult]
  cases ha : nan a <;> cases hb : nan b
  · exact ordered a b ha hb
  · have no : signaling a = false := by simp [signaling,ha]
    cases h : signaling b <;> simp [special,no]
  · have no : signaling b = false := by simp [signaling,hb]
    cases h : signaling a <;> simp [special,no]
  cases signaling a <;> cases signaling b <;> rfl

theorem capEq (a b : Word) :
    fpMinMax fpFormat64 false false a b =
      (minimum .arm64 a b,BehaviourPenalty.ARM64.stickyBits (minimumFlags .arm64 a b)) := by
  apply Prod.ext
  · exact minValue a b
  change (if signaling a || signaling b then fpsrIOC else 0#32) = _
  simp [minimumFlags,BehaviourPenalty.ARM64.stickyBits]

end Libp2p.ScoreDelivery.ARM64
