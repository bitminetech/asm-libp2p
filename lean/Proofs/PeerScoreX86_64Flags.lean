import Proofs.PeerScoreX86_64Held
import Proofs.ScoreMeshLeaveX86_64Memory
import Proofs.BehaviourPenaltyX86_64Conversion
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat

private abbrev stickyOnly (flags : BitVec 32) : Prop := flags &&& 0xffffffc0#32 = 0#32

private theorem sticky_union {a b : BitVec 32} (ha : stickyOnly a) (hb : stickyOnly b) :
    stickyOnly (a ||| b) := by
  unfold stickyOnly at *
  rw [BitVec.and_or_distrib_right, ha, hb]
  rfl

private theorem sticky_round_choices (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    stickyOnly (if p then (if q then 0 else if r then 0x30 else 0x20) else 0x28) := by
  unfold stickyOnly
  split
  · split
    · decide
    · split <;> decide
  · decide

private theorem round_flags_sticky (f : Fmt) (rc : Nat) (neg : Bool) (m : Nat) (e : Int) :
    stickyOnly (roundPack f rc neg m e).2 := by
  unfold roundPack
  change stickyOnly ((if _ then ((_ : Word), if _ then 0 else if _ then 0x30 else 0x20)
    else ((_ : Word), 0x28)).2)
  rw [apply_ite (fun p : Word × BitVec 32 => p.2)]
  exact sticky_round_choices _ _ _

private theorem product_flags_sticky (f : Fmt) (rc : Nat) (a b : Word) :
    stickyOnly (fmul f rc a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold fmul
  dsimp only
  split
  · exact snan
  · split
    · exact snan
    · split
      · split
        · change stickyOnly fIE
          unfold stickyOnly
          decide
        · exact de
      · split
        · exact de
        · generalize sig f a = sa
          generalize sig f b = sb
          cases sa
          cases sb
          exact sticky_union (round_flags_sticky _ _ _ _ _) de


private theorem sumFlags (f : Fmt) (rc : Nat) (sub : Bool) (a b : Word) :
    stickyOnly (faddsub f rc sub a b).2 := by
  have snan : stickyOnly (if f.isSNaN a || f.isSNaN b then fIE else 0) := by
    split <;> rfl
  have de : stickyOnly (if f.isDenormal a || f.isDenormal b then fDE else 0) := by
    split <;> rfl
  unfold faddsub
  dsimp only
  by_cases ha : f.isNaN a
  · rw [if_pos ha]; exact snan
  rw [if_neg ha]
  by_cases hb : f.isNaN b
  · rw [if_pos hb]; exact snan
  rw [if_neg hb]
  by_cases hi : (f.isInf a && f.isInf b) = true
  · rw [if_pos hi]
    split <;> first | exact (show stickyOnly 0 from by decide) | exact (show stickyOnly fIE from by decide)
  rw [if_neg hi]
  by_cases ia : f.isInf a
  · rw [if_pos ia]; exact de
  rw [if_neg ia]
  by_cases ib : f.isInf b
  · rw [if_pos ib]; exact de
  rw [if_neg ib]
  by_cases hz : (f.isZero a && f.isZero b) = true
  · rw [if_pos hz]; exact (show stickyOnly 0 from by decide)
  rw [if_neg hz]
  by_cases zb : f.isZero b
  · rw [if_pos zb]; exact de
  rw [if_neg zb]
  by_cases za : f.isZero a
  · rw [if_pos za]; exact de
  rw [if_neg za]
  generalize sig f a = sa
  generalize sig f b = sb
  rcases sa with ⟨ma,ea⟩
  rcases sb with ⟨mb,eb⟩
  dsimp only
  let d := ea-eb
  generalize (if d.natAbs ≤ f.mw + 3 then
    (if 0 ≤ d then (ma <<< d.toNat,mb,eb) else (ma,mb <<< d.natAbs,ea))
    else if 0 < d then (ma <<< 3,1,ea-3) else (1,mb <<< 3,eb-3) : Nat × Nat × Int) = triple
  rcases triple with ⟨x,y,e⟩
  dsimp only
  generalize (if f.sign a then -(x : Int) else x) + (if f.sign b != sub then -(y : Int) else y) = v
  by_cases hv : (v == 0) = true
  · rw [if_pos hv]; exact de
  rw [if_neg hv]
  exact sticky_union (round_flags_sticky _ _ _ _ _) de


private theorem comparisonFlags (a b : Word) :
    stickyOnly (preFlags binary64 false a b) := by
  unfold preFlags
  split <;> split <;> rfl

theorem control (m f : BitVec 32) (ok : stickyOnly f) :
    (m ||| f) &&& 0xffffffc0#32 = m &&& 0xffffffc0#32 ∧
    mxcsrRC (m ||| f) = mxcsrRC m ∧
    (((m ||| f) >>> 7) &&& 63#32) = (m >>> 7) &&& 63#32 := by
  refine ⟨by rw [BitVec.and_or_distrib_right,show f &&& 0xffffffc0#32 = 0#32 from ok,BitVec.or_zero], ?_⟩
  have project (n : Nat) (k : BitVec 32) (fit : (0xffffffc0#32 >>> n) &&& k = k) :
      ((f >>> n) &&& k) = 0#32 := by
    have p := congrArg (fun z : BitVec 32 => (z >>> n) &&& k) ok
    simpa only [BitVec.ushiftRight_and_distrib,BitVec.and_assoc,fit,
      BitVec.zero_ushiftRight,BitVec.zero_and] using p
  simp only [mxcsrRC,BitVec.ushiftRight_or_distrib,BitVec.and_or_distrib_right,
    project 7 63#32 (by decide),project 13 3#32 (by decide),BitVec.or_zero,and_self]
  all_goals try rw [project 13 3 (by decide),project 7 63 (by decide),BitVec.or_zero,BitVec.or_zero]; exact ⟨rfl,rfl⟩

def controlCmp (m : BitVec 32) (a b : Word) :=
  control m _ (comparisonFlags a b)
def controlSum (m : BitVec 32) (sub : Bool) (a b : Word) :=
  control m _ (sumFlags binary64 0 sub a b)
def controlMul (m : BitVec 32) (a b : Word) :=
  control m _ (product_flags_sticky binary64 0 a b)

private theorem convertFlags (a : Word) (top : a.getLsbD 63 = false) :
    stickyOnly (i2f binary64 true 0 a).2 := by
  rw [BehaviourPenalty.X86_64.signedConvert_flags a top]
  split <;> rfl
def controlConvert (m : BitVec 32) (a : Word) (top : a.getLsbD 63 = false) :=
  control m _ (convertFlags a top)

end Libp2p.PeerScore.X86_64
