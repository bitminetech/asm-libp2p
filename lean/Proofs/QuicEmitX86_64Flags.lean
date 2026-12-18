import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Proofs.QuicEmitX86_64Observations
namespace Libp2p.QuicEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false
open PeerEvict.X86_64 (Stable readStored)
open StreamQueue.X86_64 (weaken self)

variable {r : Rights} {b : Word} {s t u : Cpu} {q : Request} {initial : Cursor}
  {m n : Mem} {rs : List Record} {z : Spot} {P : Word → Prop}


theorem belowEq (a b : Word) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a ≤ b) := by
  change (Cc.eval .b (Flags.sub .q a b f) || Cc.eval .e (Flags.sub .q a b f)) = _
  rw [PeerEvict.X86_64.carry,OnStreamClose.X86_64.eqFlag]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,BitVec.le_def]
  bv_omega

theorem select (a b : Word) (f : Flags) :
    (if Cc.eval .a (Flags.sub .q a b f) then b else a) = least a b := by
  rw [PeerEvict.X86_64.above]
  simp [least,BitVec.le_def]
  split <;> split <;> bv_omega

theorem mask80 (x : Word) :
    Value.trunc .d (x &&& 80#64) = x &&& 80#64 := by
  change (x &&& 80#64) &&& 0xffffffff#64 = _
  rw [BitVec.and_assoc]
  rfl

theorem ne80 (x : Word) (f : Flags) :
    Cc.eval .ne (Flags.sub .d (x &&& 80#64) 80#64 f) = !decide (x &&& 80#64 = 80#64) := by
  rw [OnStreamClose.X86_64.ne32Flag]
  have small : Slot.low32 (x &&& 80#64) = x &&& 80#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    by_cases lt : j < 32
    · simp [Slot.low32,BitVec.getLsbD_setWidth,lt,hj]
    · have clear : (80#64).getLsbD j = false := by
        change (80#64).toNat.testBit j = false
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by decide : (80#64).toNat < 2^32) (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [Slot.low32,BitVec.getLsbD_setWidth,BitVec.getLsbD_and,clear,Bool.and_false]
  rw [small,show Slot.low32 80#64 = 80#64 from rfl]
  simp
  exact Bool.eq_iff_iff.mpr (by simp)

end Libp2p.QuicEmit.X86_64
