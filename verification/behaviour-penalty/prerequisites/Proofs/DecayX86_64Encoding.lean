import Proofs.DecayARM64Rounding
import Proofs.DecayX86_64Rounding
import X86.SoftFloat

namespace Libp2p.Decay.X86_64

open X86.SoftFloat

set_option maxRecDepth 80000
set_option maxHeartbeats 4000000

attribute [local irreducible] shiftOut

private theorem roundPack_bits (f : Fmt) (negative : Bool) (coefficient : Nat) (power : Int) :
    let normal := ((coefficient.log2 + 1 : Nat) : Int) - ((f.mw : Int) + 1)
    let subnormal := 1 - (bias f : Int) - (f.mw : Int) - power
    let (truncated, remainder, half) := shiftOut coefficient (max normal subnormal)
    let rounded := if roundsUp 0 negative truncated remainder half then truncated + 1 else truncated
    let k := if subnormal ≤ normal then (power + normal + f.mw + bias f - 1).toNat else 0
    let bits := k * 2^f.mw + rounded
    let limit := (2^f.ew - 1) * 2^f.mw
    let signBit := if negative then 2^(f.ew + f.mw) else 0
    (roundPack f 0 negative coefficient power).1 = BitVec.ofNat 64 (signBit + min bits limit) := by
  let normal := ((coefficient.log2 + 1 : Nat) : Int) - ((f.mw : Int) + 1)
  let subnormal := 1 - (bias f : Int) - (f.mw : Int) - power
  let raw := shiftOut coefficient (max normal subnormal)
  let q := if roundsUp 0 negative raw.1 raw.2.1 raw.2.2 then raw.1 + 1 else raw.1
  let k := if subnormal ≤ normal then (power + normal + f.mw + bias f - 1).toNat else 0
  let bits := k * 2^f.mw + q
  let limit := (2^f.ew - 1) * 2^f.mw
  let signBit := if negative then 2^(f.ew + f.mw) else 0
  unfold roundPack
  change (if bits < limit then (_ : Word × BitVec 32) else _).1 =
    BitVec.ofNat 64 (signBit + min bits limit)
  by_cases strict : bits < limit
  · rw [if_pos strict, Nat.min_eq_left (Nat.le_of_lt strict)]
  · rw [if_neg strict, Nat.min_eq_right (Nat.le_of_not_gt strict)]
    rfl

private theorem softfloat_encoding (negative : Bool) (coefficient : Nat) (nonzero : coefficient ≠ 0)
    (power : Int) :
    let quantum := max (-1074 : Int) (power + Int.ofNat coefficient.log2 - 52)
    let q := (round coefficient (quantum - power)).1
    let signBit : Nat := if negative then 2^63 else 0
    let index := (quantum + 1074).toNat
    (roundPack binary64 0 negative coefficient power).1 =
      BitVec.ofNat 64 (signBit + min (index * 2^52 + q) (2047 * 2^52)) := by
  let quantum := max (-1074 : Int) (power + Int.ofNat coefficient.log2 - 52)
  let shift := quantum - power
  let q := (round coefficient shift).1
  let signBit : Nat := if negative then 2^63 else 0
  let index := (quantum + 1074).toNat
  let modelNormal : Int := ((coefficient.log2 + 1 : Nat) : Int) - ((binary64.mw : Int) + 1)
  let modelSubnormal : Int := 1 - (bias binary64 : Int) - (binary64.mw : Int) - power
  have width : (binary64.mw : Int) = 52 := rfl
  have offset : (bias binary64 : Int) = 1023 := rfl
  have mant : max modelNormal modelSubnormal = shift := by
    unfold modelNormal modelSubnormal
    dsimp only [shift, quantum]
    rw [width, offset]
    simp only [Int.natCast_add, Int.ofNat_eq_natCast, Int.max_def]
    split <;> split <;> omega
  have k : (if modelSubnormal ≤ modelNormal
      then (power + modelNormal + (binary64.mw : Int) + (bias binary64 : Int) - 1).toNat else 0) = index := by
    unfold index quantum modelNormal modelSubnormal
    rw [width, offset]
    simp only [Int.natCast_add, Int.ofNat_eq_natCast, Int.max_def]
    split <;> split <;> omega
  rw [roundPack_bits]
  dsimp only
  unfold modelNormal modelSubnormal at mant k
  rw [k, mant]
  have rounded : (if roundsUp 0 negative (shiftOut coefficient shift).1
      (shiftOut coefficient shift).2.1 (shiftOut coefficient shift).2.2
      then (shiftOut coefficient shift).1 + 1 else (shiftOut coefficient shift).1) = q :=
    congrArg Prod.fst (roundedAt coefficient nonzero shift negative)
  rw [rounded]
  have signed : (if negative then 2^(binary64.ew + binary64.mw) else 0) = signBit := rfl
  have mantissa : 2^binary64.mw = 2^52 := rfl
  have maxExp : (2^binary64.ew - 1) = 2047 := rfl
  rw [signed, mantissa, maxExp]

/-- The softfloat and independent binary64 profiles encode the same rounded
    coefficient, including subnormal promotion and overflow. -/
theorem roundPack_value (negative : Bool) (coefficient : Nat) (nonzero : coefficient ≠ 0)
    (power : Int) :
    (roundPack binary64 0 negative coefficient power).1 =
      (roundProduct negative coefficient power).1 := by
  let quantum := max (-1074 : Int) (power + Int.ofNat coefficient.log2 - 52)
  let shift := quantum - power
  let q := (round coefficient shift).1
  let signBit : Nat := if negative then 2^63 else 0
  let index := (quantum + 1074).toNat
  have quantumMin : -1074 ≤ quantum := Int.le_max_left _ _
  have model :
      (roundPack binary64 0 negative coefficient power).1 =
        BitVec.ofNat 64 (signBit + min (index * 2^52 + q) (2047 * 2^52)) :=
    softfloat_encoding negative coefficient nonzero power
  rw [model]
  have projected :
      (roundProduct negative coefficient power).1 =
        if quantum = -1074 ∧ q < 2^52 then encode negative 0 q
        else
          let carry := 2^53 ≤ q
          let e := quantum + if carry then 1076 else 1075
          if e ≥ 2047 then encode negative 2047 0
          else encode negative e.toNat ((if carry then q / 2 else q) - 2^52) := by
    unfold roundProduct
    rw [if_neg nonzero]
    dsimp only
    have fstIf {p : Prop} [Decidable p] (a b : Word × Flags) :
        (if p then a else b).1 = if p then a.1 else b.1 := by
      by_cases h : p <;> simp [h]
    simp only [fstIf]
    rfl
  rw [projected]
  have qMax : q ≤ 2^53 := ARM64.roundedUpper coefficient nonzero power
  have indexInt : (index : Int) = quantum + 1074 := Int.toNat_of_nonneg (by omega)
  by_cases sub : quantum = -1074 ∧ q < 2^52
  · obtain ⟨subPower, small⟩ := sub
    rw [if_pos ⟨subPower, small⟩]
    have idxZero : index = 0 := by omega
    rw [idxZero, Nat.zero_mul, Nat.zero_add, Nat.min_eq_left (by omega)]
    rfl
  · rw [if_neg sub]
    have qMin : 2^52 ≤ q := by
      by_cases atFloor : quantum = -1074
      · omega
      · apply ARM64.roundedLower coefficient nonzero power quantum
        unfold quantum at atFloor ⊢
        rw [Int.max_def] at atFloor ⊢
        split <;> simp_all
    dsimp only
    by_cases carry : 2^53 ≤ q
    · have exactCarry : q = 2^53 := by omega
      rw [if_pos carry]
      by_cases over : quantum + 1076 ≥ 2047
      · rw [if_pos over, Nat.min_eq_right (by omega)]
        rfl
      · rw [if_neg over, Nat.min_eq_left (by omega)]
        rw [exactCarry]
        unfold encode
        have exp : (quantum + 1076).toNat = index + 2 := by omega
        rw [exp]
        apply congrArg (BitVec.ofNat 64)
        rw [if_pos (Nat.le_refl (2^53))]
        omega
    · rw [if_neg carry]
      by_cases over : quantum + 1075 ≥ 2047
      · rw [if_pos over, Nat.min_eq_right (by omega)]
        rfl
      · rw [if_neg over, Nat.min_eq_left (by omega)]
        unfold encode
        have exp : (quantum + 1075).toNat = index + 1 := by omega
        rw [exp]
        apply congrArg (BitVec.ofNat 64)
        rw [if_neg carry]
        omega

end Libp2p.Decay.X86_64
