import Proofs.ScoreDeliveryARM64Number
import Proofs.SeenTailRISCV64Steps
import Proofs.ScoreDeliveryRISCV64Control
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open BehaviourPenalty.ARM64 (magnitudeNat nanEq signalEq)
open BehaviourPenalty (encode roundUnits nearest addCount isInfinity)
open SeenTail (signMask signMask_eq)

def key (x : Word) := x ^^^ (signMask x >>> (1 : Nat))

theorem keyInt (x : Word) : (key x).toInt =
    if x.msb then (-1 : Int) - ((magnitude x).toNat : Int) else ((magnitude x).toNat : Int) := by
  unfold key
  rw [signMask_eq]
  cases h : x.msb
  · have bound := BitVec.msb_eq_false_iff_two_mul_lt.mp h
    rw [if_neg (by omega : ¬2^63 ≤ x.toNat)]
    simp [BitVec.toInt_eq_msb_cond,h,magnitudeNat,Nat.mod_eq_of_lt (by omega : x.toNat < 2^63)]
  have bound := BitVec.msb_eq_true_iff_two_mul_ge.mp h
  rw [if_pos (by omega : 2^63 ≤ x.toNat)]
  have same : x ^^^ (BitVec.allOnes 64 >>> (1 : Nat)) = ~~~(magnitude x) := by
    change x ^^^ 0x7fffffffffffffff#64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have below : i < 63 ∨ i = 63 := by omega
    rcases below with low | rfl
    · have one : (0x7fffffffffffffff#64).getLsbD i = true := by
        change (BitVec.ofNat 64 (2^63-1)).getLsbD i = true
        rw [BitVec.getLsbD_ofNat,Nat.testBit_two_pow_sub_one]
        simp [low,hi]
      simp only [magnitude,BitVec.getLsbD_not,BitVec.getLsbD_and,BitVec.getLsbD_xor,hi,one]; simp
    · have top : x.getLsbD 63 = true := h
      simp [magnitude,BitVec.getLsbD_not,top]
  rw [same,BitVec.toInt_eq_toNat_cond,BitVec.toNat_not,magnitudeNat,if_pos rfl]
  split <;> omega

theorem keyCmp (a b : Word) : (key b).toInt ≤ (key a).toInt ↔ less a b = false := by
  rw [keyInt,keyInt,less]
  cases ha : a.msb <;> cases hb : b.msb <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.lt_def] <;> simp <;> try omega

theorem shiftTest (x : Word) :
    (0xffe0000000000000#64).toNat < (x <<< (1 : Nat)).toNat ↔ nan x = true := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,nan,decide_eq_true_eq]
  change 0xffe0000000000000 < x.toNat * 2^1 % 2^64 ↔ 0x7ff0000000000000 < (magnitude x).toNat
  rw [magnitudeNat]
  omega

theorem quietTest (x : Word) (n : nan x = true) :
    (x <<< (12 : Nat)).toInt < (0#64).toInt ↔ signaling x = false := by
  rw [signalEq,BehaviourPenalty.isSignaling,← nanEq,n,Bool.true_and]
  rw [BitVec.toInt_eq_toNat_cond]
  unfold BehaviourPenalty.fraction
  have h : (x <<< (12 : Nat)).toNat < 2^64 := (x <<< (12 : Nat)).isLt
  simp [BitVec.getLsbD,Nat.testBit_eq_decide_div_mod_eq,Nat.shiftLeft_eq]
  split <;> omega

private theorem bounded (neg : Bool) (e f : Nat) (h : e*2^52 + f ≤ 2047*2^52) :
    nan (encode neg e f) = false := by
  unfold nan
  rw [decide_eq_false_iff_not]
  change ¬ (0x7ff0000000000000 < (magnitude _).toNat)
  rw [magnitudeNat,encode,BitVec.toNat_ofNat]
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

private theorem roundSafe (neg : Bool) (n : Nat) : nan (roundUnits neg n).1 = false := by
  unfold roundUnits
  split
  · exact bounded _ _ _ (by omega)
  rename_i large
  have pos : n ≠ 0 := by omega
  have ge : 52 ≤ n.log2 := (Nat.le_log2 pos).2 (by omega)
  have h : n / 2^(n.log2-52) < 2^53 := by
    apply (Nat.div_lt_iff_lt_mul (by exact Nat.two_pow_pos _)).2
    rw [← Nat.pow_add,show 53 + (n.log2-52) = n.log2+1 by omega]
    exact (Nat.log2_lt pos).1 (by omega)
  have sig : (nearest n (n.log2-52)).1 ≤ 2^53 := by
    simp only [nearest]; split <;> omega
  dsimp only
  generalize nearest n (n.log2-52) = pair at sig ⊢
  obtain ⟨k,inx⟩ := pair
  change k ≤ 2^53 at sig
  try dsimp only
  by_cases carry : k = 2^53
  · simp only [carry,if_true]; split <;> apply bounded <;> omega
  simp only [if_neg carry]; split <;> apply bounded <;> omega

theorem canonical (x : Word) (n : nan (increase .riscv64 x).1 = true) :
    (increase .riscv64 x).1 = 0x7ff8000000000000 := by
  simp only [increase,BehaviourPenalty.update,addCount,if_true] at n ⊢
  split at n
  · rename_i h; rw [if_pos h]
  rename_i h
  split at n
  · rw [nanEq] at n
    exact False.elim (h n)
  rw [roundSafe] at n
  contradiction

end Libp2p.ScoreDelivery.RISCV64
