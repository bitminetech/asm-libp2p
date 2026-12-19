import Proofs.ScoreMeshLeaveRISCV64Unpack
import Proofs.ScoreMeshLeaveRISCV64NanSteps
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


theorem maxExp (x : Word) : counterExponent x = 2047#64 ↔ exponent x = 2047 := by
  rw [← BitVec.toNat_inj, exponent_word]
  rfl

theorem noFrac (x : Word) : frac x = 0#64 ↔ fraction x = 0 := by
  unfold frac
  rw [← BitVec.toNat_inj,fraction_word]
  rfl

theorem quietBit (x : Word) : frac x >>> (51 : Nat) = 0#64 ↔ fraction x < 2^51 := by
  change frac x >>> (51 : Nat) = 0 ↔ _
  rw [shiftedZero,frac,fraction_word]

theorem specialPath {x y : Word} (ord : key y ≤ key x) (special : exponent x = 2047) :
    Flow 59 137 376 (fields x y) (answer (Binary64.rvAdd x y)) := by
  have start := exceptional x (counterExponent x) (counterExponent y) (frac x) (frac y)
    (bit (sign x)) (bit (sign x != sign y)) 2047 0 (beq_iff_eq.mpr ((maxExp x).mpr special))
  by_cases zx : fraction x = 0
  · have zero : (frac x != 0#64) = false := by rw [(noFrac x).mpr zx];rfl
    by_cases sy : exponent y = 2047
    · have zy : fraction y = 0 := by
        rw [BitVec.le_def,key_nat,key_nat] at ord
        unfold exponent at sy special
        unfold fraction at zx ⊢
        omega
      have eq : (counterExponent y != 2047#64) = false := by rw [(maxExp y).mpr sy];rfl
      by_cases same : sign x = sign y
      · have common : (bit (sign x != sign y) == 0#64) = true := by rw [same];simp [bit]
        simp [Binary64.rvAdd,isNaN,isInfinity,special,sy,zx,zy,same]
        exact (start.seq (infPair _ _ _ _ _ _ _ zero eq common)).weaken (m := 376) (by decide)
      · have opposite : (bit (sign x != sign y) == 0#64) = false := by rw [bne_iff_ne.mpr same];rfl
        simp [Binary64.rvAdd,isNaN,isInfinity,special,sy,zx,zy,same]
        exact ((start.seq (infCancel _ _ _ _ _ _ _ zero eq opposite)).seq (nanBits _)).weaken (m := 376) (by decide)
    · have diff := bne_iff_ne.mpr (mt (maxExp y).mp sy)
      simp [Binary64.rvAdd,isNaN,isInfinity,special,sy,zx]
      exact (start.seq (infSingle _ _ _ _ _ _ _ zero diff)).weaken (m := 376) (by decide)
  have nan := start.seq (nanHi _ _ _ _ _ _ _ (bne_iff_ne.mpr (mt (noFrac x).mp zx)))
  by_cases sigX : fraction x < 2^51
  · have hi := beq_iff_eq.mpr ((quietBit x).mpr sigX)
    simp [Binary64.rvAdd,isSignaling,isNaN,special,zx,sigX]
    rw [bne_iff_ne.mpr zx,Bool.true_or]
    exact ((nan.seq (signalHi _ _ _ _ _ hi)).seq (nanBits _)).weaken (m := 376) (by decide)
  have qx := beq_eq_false_iff_ne.mpr (mt (quietBit x).mp sigX)
  by_cases sy : exponent y = 2047
  · have eq : (counterExponent y != 2047#64) = false := by rw [(maxExp y).mpr sy];rfl
    by_cases zy : fraction y = 0
    · have zero := beq_iff_eq.mpr ((noFrac y).mpr zy)
      simp [Binary64.rvAdd,isSignaling,isNaN,special,zx,sigX,sy,zy]
      exact ((nan.seq (quietInf _ _ _ _ _ qx eq zero)).seq (nanBits _)).weaken (m := 376) (by decide)
    have notZero := beq_eq_false_iff_ne.mpr (mt (noFrac y).mp zy)
    by_cases sigY : fraction y < 2^51
    · have signal : ((frac y >>> (51 : Nat)) != 0#64) = false := by rw [(quietBit y).mpr sigY];rfl
      simp [Binary64.rvAdd,isSignaling,isNaN,special,zx,sigX,sy,zy,sigY]
      rw [bne_iff_ne.mpr zy]
      exact ((nan.seq (signalLo _ _ _ _ _ qx eq notZero signal)).seq (nanBits _)).weaken (m := 376) (by decide)
    · have quiet := bne_iff_ne.mpr (mt (quietBit y).mp sigY)
      simp [Binary64.rvAdd,isSignaling,isNaN,special,zx,sigX,sy,zy,sigY]
      exact ((nan.seq (quietPair _ _ _ _ _ qx eq notZero quiet)).seq (nanBits _)).weaken (m := 376) (by decide)
  · have diff := bne_iff_ne.mpr (mt (maxExp y).mp sy)
    simp [Binary64.rvAdd,isSignaling,isNaN,special,zx,sigX,sy]
    rw [beq_eq_false_iff_ne.mpr sy,Bool.false_and,Bool.false_and]
    exact ((nan.seq (quietSingle _ _ _ _ _ qx diff)).seq (nanBits _)).weaken (m := 376) (by decide)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
