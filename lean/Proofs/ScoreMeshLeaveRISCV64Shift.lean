import Proofs.ScoreMeshLeaveRISCV64ShiftSteps
import Reference.ScoreMeshLeave

namespace Libp2p.ScoreMeshLeave.RISCV64.Sum

open BehaviourPenalty BehaviourPenalty.RISCV64
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

open LeanRV64D.Functions

private theorem variableLeft (x y : Word) :
    Sail.shift_bits_left x (Sail.BitVec.extractLsb y 5 0) = x <<< (y.toNat % 64) := by
  change x <<< (y.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem variableRight (x y : Word) :
    Sail.shift_bits_right x (Sail.BitVec.extractLsb y 5 0) = x >>> (y.toNat % 64) := by
  change x >>> (y.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero]


def jam (w : Word) (d : Nat) :=
  if d ≥ 64 then nonzeroBit w else (w >>> d) ||| nonzeroBit (w <<< (64-d))

theorem shift (e f a b s t : Word) (ord : f.toNat ≤ e.toNat) :
    Flow 70 83 12 (at70 e f a b s t 0)
      (at83 e (a <<< (3 : Nat)) (jam (b <<< (3 : Nat)) (e.toNat-f.toNat)) s t 0) := by
  let d := e-f
  have dist : d.toNat = e.toNat-f.toNat := BitVec.toNat_sub_of_le ord
  rw [← dist]
  by_cases zero : d = 0
  · have clear : jam (b <<< (3 : Nat)) d.toNat = b <<< (3 : Nat) := by
      apply BitVec.eq_of_toNat_eq
      rw [show ∀ w k, (jam w k).toNat = stickyRight w.toNat k from align_uses_sticky, zero]
      simp only [stickyRight, Nat.pow_zero, Nat.div_one,Nat.mod_one, if_true,show (0 : Word).toNat = 0 by rfl]
    rw [clear]
    exact level _ _ _ _ _ _ _ (beq_iff_eq.mpr zero)
  have nz := beq_eq_false_iff_ne.mpr zero
  by_cases wide : 64 ≤ d.toNat
  · rw [jam,if_pos wide]
    exact far _ _ _ _ _ _ _ nz ((lessEqualWord d 64).mpr wide)
  have lt : zopz0zKzJ_u d 64 = false := Bool.eq_false_iff.mpr (fun h => wide ((lessEqualWord d 64).mp h))
  have k := near e f a b s t 0 nz lt
  have sub : (64#64-d).toNat = 64-d.toNat :=
    BitVec.toNat_sub_of_le (show d ≤ 64#64 from Nat.le_of_lt (Nat.lt_of_not_ge wide))
  have pos : d.toNat ≠ 0 := fun h => zero (BitVec.eq_of_toNat_eq h)
  rw [variableLeft, variableRight,sub,Nat.mod_eq_of_lt (by omega : 64-d.toNat < 64),
    Nat.mod_eq_of_lt (by omega : d.toNat < 64)] at k
  rw [jam,if_neg wide]
  exact k

def frac (x : Word) := (counterMagnitude x <<< (12 : Nat)) >>> (12 : Nat)
def hidden : Word := 1#64 <<< (52 : Nat)
def expField (x : Word) := if counterExponent x = 0 then 1#64 else counterExponent x
def sigField (x : Word) := if counterExponent x = 0 then frac x else frac x ||| hidden

theorem padding (x : Word) :
    (sigField x <<< (3 : Nat)).toNat = significand x * 8 := by
  have sig : (sigField x).toNat = significand x := read_sig x
  have bound := sig_bound x
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, sig]
  exact Nat.mod_eq_of_lt (by omega)

end Libp2p.ScoreMeshLeave.RISCV64.Sum
