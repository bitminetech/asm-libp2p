import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega

namespace Libp2p.McSent

set_option linter.unusedSimpArgs false

abbrev Word := BitVec 64

def fixedBytes : Nat := 80
def maxPeers : Nat := 65535
def queryBytes : Nat := 16

def counterOffset (peer : BitVec 64) : Nat := fixedBytes + (peer.toNat / 32) * 8
def bitShift (peer : BitVec 64) : BitVec 64 := (peer &&& 31) <<< (1#64)
def extractCounter (word shift : BitVec 64) : BitVec 64 := (word >>> shift) &&& 3

def allowed (word peer configured : BitVec 64) : Prop :=
  (extractCounter word (bitShift peer)).toNat < min configured.toNat 3
instance (word peer configured : BitVec 64) : Decidable (allowed word peer configured) :=
  inferInstanceAs (Decidable (_ < _))

def replaceCounter (word shift value : BitVec 64) : BitVec 64 :=
  BitVec.or (BitVec.and word (BitVec.not (3#64 <<< shift))) (value <<< shift)

def result (word peer configured : BitVec 64) : BitVec 64 :=
  if allowed word peer configured then 1 else 0

def update (word peer configured : BitVec 64) : BitVec 64 :=
  if allowed word peer configured then
    let shift := bitShift peer
    replaceCounter word shift (extractCounter word shift + 1#64)
  else word

structure Geometry (entry query output peer : BitVec 64) (entryBytes peerCount : Nat) : Prop where
  entryAligned : entry.toNat % 8 = 0
  queryAligned : query.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  peerBound : peer.toNat < peerCount
  slotsBound : peerCount ≤ maxPeers
  fullEntry : entryBytes = fixedBytes + ((peerCount + 31) / 32) * 8
  stateSpan : entry.toNat + entryBytes ≤ 2^64
  querySpan : query.toNat + queryBytes ≤ 2^64
  outputSpan : output.toNat + 8 ≤ 2^64

theorem offset_fits {entry query output peer : Word} {bytes peerCount : Nat}
    (geometry : Geometry entry query output peer bytes peerCount) :
    counterOffset peer % 8 = 0 ∧ counterOffset peer + 8 ≤ bytes := by
  rw [geometry.fullEntry]
  unfold counterOffset fixedBytes
  have peerBound := geometry.peerBound
  constructor <;> omega

theorem shift_bound (peer : BitVec 64) : (bitShift peer).ult 63 = true := by
  have low : peer.toNat &&& 31 ≤ 31 := Nat.and_le_right
  simp only [bitShift, BitVec.ult, decide_eq_true_eq, BitVec.shiftLeft_eq',
    BitVec.toNat_shiftLeft, BitVec.toNat_and]
  change ((peer.toNat &&& 31) <<< 1) % (2^64) < 63
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem mask_bit (i : Nat) : (3#64).getLsbD i = decide (i < 2) := by
  change Nat.testBit 3 i = _
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.testBit_add_one, Nat.testBit_add_one]
      simp [show ¬ i + 1 + 1 < 2 by omega]

private theorem field_bit (word shift : BitVec 64) (i : Nat) :
    (extractCounter word shift).getLsbD i = (word.getLsbD (shift.toNat + i) && decide (i < 2)) := by
  simp [extractCounter, BitVec.ushiftRight_eq', mask_bit]

private theorem small_bit (value : BitVec 64) (small : value.toNat < 4) (i : Nat) (above : 2 ≤ i) :
    value.getLsbD i = false := by
  change value.toNat.testBit i = false
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0 < 2) above))

private theorem extract_small (word shift : BitVec 64) : (extractCounter word shift).toNat < 4 := by
  unfold extractCounter
  rw [BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem next_small (word shift : BitVec 64) (room : (extractCounter word shift).ult 3 = true) :
    (extractCounter word shift + 1#64).toNat < 4 := by
  simp only [BitVec.ult, decide_eq_true_eq] at room
  change (extractCounter word shift).toNat < 3 at room
  rw [BitVec.toNat_add]
  change ((extractCounter word shift).toNat + 1) % (2^64) < 4
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem addition_or (x y : BitVec 64) (disjoint : x &&& y = 0#64) : x + y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  have bit := congrArg (fun w : BitVec 64 => w.getLsbD i) disjoint
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at bit
  rw [BitVec.getLsbD_add fit, BitVec.carry_of_and_eq_zero disjoint, BitVec.getLsbD_or]
  cases left : x.getLsbD i <;> cases right : y.getLsbD i <;> simp_all

private theorem replacement_add (word shift value : BitVec 64) (small : value.toNat < 4) :
    replaceCounter word shift value =
      (word &&& ~~~(3#64 <<< shift)) + (value <<< shift) := by
  unfold replaceCounter
  symm
  apply addition_or
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft',
    BitVec.getLsbD_zero, mask_bit, decide_eq_true fit, Bool.true_and]
  by_cases below : i < shift.toNat
  · simp [below]
  · by_cases inside : i - shift.toNat < 2
    · simp [below, inside]
    · rw [small_bit value small (i - shift.toNat) (by omega)] <;> simp [below, inside]

private theorem replacement_bit (word shift value : BitVec 64) (small : value.toNat < 4)
    (i : Nat) (fit : i < 64) :
    (replaceCounter word shift value).getLsbD i =
      if shift.toNat ≤ i ∧ i < shift.toNat + 2 then value.getLsbD (i - shift.toNat) else word.getLsbD i := by
  change (((word &&& ~~~(3#64 <<< shift)) ||| (value <<< shift))).getLsbD i = _
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft',
    BitVec.getLsbD_shiftLeft', mask_bit]
  by_cases above : shift.toNat ≤ i
  · by_cases near : i < shift.toNat + 2
    · have inside : i - shift.toNat < 2 := by omega
      simp only [above, near, if_pos, and_self, decide_eq_true fit, Bool.true_and,
        decide_eq_false (by omega : ¬i < shift.toNat), Bool.not_false, decide_eq_true inside,
        Bool.not_true, Bool.and_false, Bool.false_or]
    · have far : 2 ≤ i - shift.toNat := by omega
      simp [above, near, fit, show ¬i < shift.toNat by omega, show ¬i - shift.toNat < 2 by omega,
        small_bit value small _ far]
  · simp [above, fit, show i < shift.toNat by omega]

private theorem reconstruction (word shift : BitVec 64) :
    replaceCounter word shift (extractCounter word shift) = word := by
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  rw [replacement_bit _ _ _ (extract_small word shift) _ fit]
  split
  · rename_i h
    rw [field_bit, show shift.toNat + (i - shift.toNat) = i by omega]
    simp [show i - shift.toNat < 2 by omega]
  · rfl

theorem additive_increment (word shift : BitVec 64) (_width : shift.ult 63 = true)
    (room : (extractCounter word shift).ult 3 = true) :
    word + (1#64 <<< shift) = replaceCounter word shift (extractCounter word shift + 1#64) := by
  rw [replacement_add _ _ _ (next_small word shift room)]
  have original := reconstruction word shift
  rw [replacement_add _ _ _ (extract_small word shift)] at original
  have distribute : (extractCounter word shift + 1#64) <<< shift =
      (extractCounter word shift <<< shift) + (1#64 <<< shift) :=
    BitVec.shiftLeft_add_distrib (n := shift.toNat)
  rw [distribute, ← BitVec.add_assoc, original]

theorem update_selected (word shift : BitVec 64) (width : shift.ult 63 = true)
    (room : (extractCounter word shift).ult 3 = true) :
    extractCounter (replaceCounter word shift (extractCounter word shift + 1#64)) shift =
      extractCounter word shift + 1#64 := by
  have small := next_small word shift room
  simp only [BitVec.ult, decide_eq_true_eq] at width
  change shift.toNat < 63 at width
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  rw [field_bit]
  by_cases low : i < 2
  · rw [replacement_bit _ _ _ small _ (by omega), if_pos ⟨by omega, by omega⟩]
    simp [low]
  · simp [low, small_bit _ small i (by omega)]

theorem update_neighbor (word shift neighbor : BitVec 64)
    (width : shift.ult 63 = true) (otherWidth : neighbor.ult 63 = true)
    (apart : (shift + 2#64).ule neighbor = true ∨ (neighbor + 2#64).ule shift = true)
    (room : (extractCounter word shift).ult 3 = true) :
    extractCounter (replaceCounter word shift (extractCounter word shift + 1#64)) neighbor =
      extractCounter word neighbor := by
  have small := next_small word shift room
  simp only [BitVec.ult, decide_eq_true_eq] at width otherWidth
  change shift.toNat < 63 at width
  change neighbor.toNat < 63 at otherWidth
  simp only [BitVec.ule, decide_eq_true_eq, BitVec.toNat_add] at apart
  change (shift.toNat + 2) % (2^64) ≤ neighbor.toNat ∨
    (neighbor.toNat + 2) % (2^64) ≤ shift.toNat at apart
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at apart
  apply BitVec.eq_of_getLsbD_eq
  intro i fit
  rw [field_bit, field_bit]
  by_cases low : i < 2
  · have outside : ¬(shift.toNat ≤ neighbor.toNat + i ∧ neighbor.toNat + i < shift.toNat + 2) := by
      rcases apart with before | after <;> omega
    rw [replacement_bit _ _ _ small _ (by omega), if_neg outside]
  · simp [low]

def counterPtr (entry peer : BitVec 64) : BitVec 64 :=
  entry + BitVec.ofNat 64 (counterOffset peer)

def clamp (config : BitVec 64) : BitVec 64 := if config.ult 3 then config else 3

theorem clamp_toNat (configured : BitVec 64) :
    (clamp configured).toNat = min configured.toNat 3 := by
  unfold clamp
  by_cases small : configured.toNat < 3
  · have cmp : configured.ult 3 = true := by simpa [BitVec.ult] using small
    rw [if_pos cmp, Nat.min_eq_left (by omega)]
  · have cmp : configured.ult 3 ≠ true := by simpa [BitVec.ult] using small
    rw [if_neg cmp, Nat.min_eq_right (by omega)]
    rfl

theorem room_iff (word peer configured : BitVec 64) :
    (extractCounter word (bitShift peer)).ult (clamp configured) = true ↔
      allowed word peer configured := by
  simp [BitVec.ult, clamp_toNat, allowed]

theorem update_by_add (word peer configured : BitVec 64) :
    update word peer configured = if allowed word peer configured then
      word + (1#64 <<< bitShift peer) else word := by
  unfold update
  split
  · rename_i canSend
    symm
    apply additive_increment word (bitShift peer) (shift_bound peer)
    unfold allowed at canSend
    have enough : (extractCounter word (bitShift peer)).toNat < 3 :=
      Nat.lt_of_lt_of_le canSend (Nat.min_le_right configured.toNat 3)
    simpa [BitVec.ult] using enough
  · rfl

theorem counterAddress (entry peer : BitVec 64) :
    entry + 80#64 + ((peer >>> (5 : Nat)) <<< (3 : Nat)) = counterPtr entry peer := by
  have quotient : peer >>> (5 : Nat) = BitVec.ofNat 64 (peer.toNat / 32) := by
    rw [BitVec.toNat_eq]
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) peer.isLt)]
  rw [quotient]
  simp [counterPtr, counterOffset, fixedBytes, BitVec.ofNat_add, BitVec.mul_comm, BitVec.add_assoc,
    BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  rfl

end Libp2p.McSent
