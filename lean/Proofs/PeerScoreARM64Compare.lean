import Proofs.PeerScoreARM64Facts
import Proofs.PeerScoreARM64Held
import Proofs.BehaviourPenaltyARM64Conversion
import Proofs.ScoreDeliveryARM64Min
import Proofs.OnStreamCloseARM64Ready
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem sameMagnitude (a b : Word) (sign : a.msb = b.msb)
    (mag : fpAbs fpFormat64 a = fpAbs fpFormat64 b) : a = b := by
  have h : a.toNat % 2^63 = b.toNat % 2^63 :=
    (BehaviourPenalty.ARM64.magnitudeNat a).symm.trans
      ((congrArg BitVec.toNat mag).trans (BehaviourPenalty.ARM64.magnitudeNat b))
  have ha := a.isLt
  have hb := b.isLt
  apply BitVec.eq_of_toNat_eq
  cases e : b.msb
  · have p := BitVec.msb_eq_false_iff_two_mul_lt.mp (sign.trans e)
    have q := BitVec.msb_eq_false_iff_two_mul_lt.mp e
    omega
  · have p := BitVec.msb_eq_true_iff_two_mul_ge.mp (sign.trans e)
    have q := BitVec.msb_eq_true_iff_two_mul_ge.mp e
    omega

private theorem order {n : Nat} {a b : BitVec n} (ne : a ≠ b) : a < b ∨ b < a := by
  have h : a.toNat ≠ b.toNat := fun e => ne (BitVec.eq_of_toNat_eq e)
  change a.toNat < b.toNat ∨ b.toNat < a.toNat
  omega

private theorem asymm {n : Nat} {a b : BitVec n} (lt : a < b) : ¬ b < a :=
  Nat.not_lt_of_ge (Nat.le_of_lt (show a.toNat < b.toNat from lt))

theorem reverseLess (x y : BitVec fpFormat64.width) :
    ConditionHolds .LE (fpCmp fpFormat64 false x y).1 = !Binary64.less .arm64 y x := by
  unfold Binary64.less ScoreMeshLeave.Binary64.less
  cases xn : fpIsNaN fpFormat64 x <;> cases yn : fpIsNaN fpFormat64 y
  all_goals simp [fpCmp,ConditionHolds,xn,yn]
  have zs : (fpIsZero fpFormat64 y && fpIsZero fpFormat64 x) =
      (fpIsZero fpFormat64 x && fpIsZero fpFormat64 y) := Bool.and_comm _ _
  by_cases eq : x = y
  · subst y; simp [fpEq,xn]
  cases h : fpIsZero fpFormat64 x && fpIsZero fpFormat64 y
  all_goals simp [fpEq,fpLt,xn,yn,zs,h,eq,Ne.symm eq]
  all_goals try simp [xn,yn,zs,h,eq,Ne.symm eq]
  have ne : x.msb = y.msb → fpAbs fpFormat64 x ≠ fpAbs fpFormat64 y :=
    fun s v => eq (sameMagnitude x y s v)
  cases a : x.msb <;> cases b : y.msb <;> try simp [a,b]
  all_goals
    have k := ne (a.trans b.symm)
    have lt : fpAbs fpFormat64 x < fpAbs fpFormat64 y ∨
        fpAbs fpFormat64 y < fpAbs fpFormat64 x := order k
    rcases lt with less | greater
    · have opp : ¬fpAbs fpFormat64 y < fpAbs fpFormat64 x := asymm less
      simp [less,opp]
    · have opp : ¬fpAbs fpFormat64 x < fpAbs fpFormat64 y := asymm greater
      simp [greater,opp]

theorem unsignedLE (a b : Word) :
    ConditionHolds .LS (VarintLength.ARM64.compareFlags a b) = decide (a ≤ b) := by
  simp [ConditionHolds,VarintLength.ARM64.compare_carry,OnStreamClose.ARM64.compare_z]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega


end Libp2p.PeerScore.ARM64
