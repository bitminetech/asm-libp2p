import Proofs.BehaviourPenaltyX86_64Conversion

namespace Libp2p.BehaviourPenalty.X86_64

open X86.SoftFloat

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def x86RoundFlags (f : Exceptions) : BitVec 32 :=
  if f.overflow then 0x28 else if f.inexact then 0x20 else 0

private theorem rounded_projections (m : Nat) (nz : m ≠ 0) (k : Int) (neg : Bool) :
    let qr := shiftOut m k
    (if roundsUp 0 neg qr.1 qr.2.1 qr.2.2 then qr.1 + 1 else qr.1) =
      (Libp2p.Decay.round m k).1 ∧
    (qr.2.1 != 0) = (Libp2p.Decay.round m k).2 := by
  have raw := Libp2p.Decay.X86_64.roundedAt m nz k neg
  generalize h : shiftOut m k = trip at raw ⊢
  obtain ⟨q,r,b⟩ := trip
  exact ⟨congrArg Prod.fst raw, congrArg Prod.snd raw⟩

private theorem roundPack_exact_unit_flags (negative : Bool) (m : Nat) (nz : m ≠ 0) (e : Int)
    (atLeastUnit : -1074 ≤ e) :
    let quantum := max (-1074 : Int) (e + (m.log2 : Int) - 52)
    let rounded := Libp2p.Decay.round m (quantum - e)
    let exp := (quantum + 1074).toNat
    (roundPack binary64 0 negative m e).2 =
      if exp * 2^52 + rounded.1 < 2047 * 2^52 then
        if rounded.2 then 0x20 else 0 else 0x28 := by
  let k := (m.log2 : Int) - 52
  let tiny := -1074 - e
  let q := max (-1074 : Int) (e + (m.log2 : Int) - 52)
  let step := q - e
  have tinyNonpos : tiny ≤ 0 := by dsimp [tiny]; omega
  have maxShift : max k tiny = step := by
    dsimp [step, q, k, tiny]
    rw [Int.max_def, Int.max_def]
    split <;> split <;> omega
  have expIndex : (if tiny ≤ k then (e + k + ((52 : Nat) : Int) + ((1023 : Nat) : Int) - 1).toNat else 0) =
      (q + 1074).toNat := by
    dsimp [q, tiny, k]
    rw [Int.max_def]
    split <;> split <;> omega
  have normal : (((m.log2 + 1 : Nat) : Int) - ((binary64.mw : Nat) + 1 : Int)) = k := by
    change ((m.log2 + 1 : Nat) : Int) - 53 = k
    dsimp [k]
    omega
  have tinyEq : (1 : Int) - (bias binary64 : Int) - (binary64.mw : Int) - e = tiny := rfl
  have width : (binary64.mw : Nat) = 52 := rfl
  have expBias : (bias binary64 : Nat) = 1023 := rfl
  have lim : 2^binary64.ew - 1 = 2047 := rfl
  have registered := roundPack_flags binary64 0 negative m e
  dsimp only at registered ⊢
  rw [normal, tinyEq, maxShift, width, expBias, lim, expIndex] at registered
  rw [registered]
  have rounded := rounded_projections m nz step negative
  dsimp only at rounded
  rw [rounded.1]
  change (if (q + 1074).toNat * 2^52 + _ < 2047 * 2^52 then _ else _) =
    (if (q + 1074).toNat * 2^52 + _ < 2047 * 2^52 then _ else _)
  split <;> rename_i fits
  · change _ = (if (Libp2p.Decay.round m step).2 then 0x20 else 0)
    by_cases harmless : step ≤ 0
    · have flags : (Libp2p.Decay.round m step).2 = false := by
        simp [Libp2p.Decay.round, harmless]
      rw [flags]
      have remainder : (shiftOut m step).2.1 = 0 := by
        have h := rounded.2
        rwa [flags, bne_eq_false_iff_eq] at h
      simp [remainder]
    · have kPos : 0 < k := by rw [← maxShift, Int.max_def] at harmless; split at harmless <;> omega
      have noTiny (test : Bool) :
          ¬ e + k + ((if test then 52 + 1 else 52 : Nat) : Int) < 1 - ((1023 : Nat) : Int) := by
        cases test <;> simp <;> omega
      rw [if_neg (noTiny _), ← rounded.2]
      by_cases clear : (shiftOut m step).2.1 = 0 <;> simp [clear]
  · rfl

private theorem independent_round_flags (negative : Bool) (m : Nat) (nz : m ≠ 0) (e : Int) :
    let quantum := max (-1074 : Int) (e + (m.log2 : Int) - 52)
    let rounded := Libp2p.Decay.round m (quantum - e)
    let exp := (quantum + 1074).toNat
    let r := Libp2p.Decay.roundProduct negative m e
    (if r.2.overflow then 0x28 else if r.2.inexact then 0x20 else 0 : BitVec 32) =
      if exp * 2^52 + rounded.1 < 2047 * 2^52 then
        if rounded.2 then 0x20 else 0 else 0x28 := by
  let quantum := max (-1074 : Int) (e + (m.log2 : Int) - 52)
  let rounded := Libp2p.Decay.round m (quantum - e)
  let i := (quantum + 1074).toNat
  have low : -1074 ≤ quantum := Int.le_max_left _ _
  have cast : ((i : Nat) : Int) = quantum + 1074 := Int.toNat_of_nonneg (by omega)
  have upper : rounded.1 ≤ 2^53 := Libp2p.Decay.ARM64.roundedUpper m nz e
  have nonfloor (h : quantum ≠ -1074) : 2^52 ≤ rounded.1 := by
    apply Libp2p.Decay.ARM64.roundedLower m nz e quantum
    unfold quantum at h ⊢
    rw [Int.max_def] at h ⊢
    split <;> simp_all
  have projection :
      let flags := (Libp2p.Decay.roundProduct negative m e).2
      (flags.overflow, flags.inexact) =
        if quantum = -1074 ∧ rounded.1 < 2^52 then (false, rounded.2)
        else if quantum + (if 2^53 ≤ rounded.1 then 1076 else 1075) ≥ 2047 then (true, true)
        else (false, rounded.2) := by
    dsimp only
    unfold Libp2p.Decay.roundProduct
    rw [if_neg nz]
    by_cases sub : quantum = -1074 ∧ rounded.1 < 2^52
    · erw [if_pos sub, if_pos sub]
      rfl
    · erw [if_neg sub, if_neg sub]
      by_cases over : quantum + (if 2^53 ≤ rounded.1 then 1076 else 1075) ≥ 2047
      · erw [if_pos over, if_pos over]
      · erw [if_neg over, if_neg over]
        rfl
  dsimp only at projection ⊢
  let report := fun f : Bool × Bool => if f.1 then 0x28#32 else if f.2 then 0x20#32 else 0#32
  change report ((Libp2p.Decay.roundProduct negative m e).2.overflow,
      (Libp2p.Decay.roundProduct negative m e).2.inexact) =
    (if i * 2^52 + rounded.1 < 2047 * 2^52 then _ else _)
  rw [projection]
  by_cases sub : quantum = -1074 ∧ rounded.1 < 2^52
  · have zero : i = 0 := by omega
    have fit : i * 2^52 + rounded.1 < 2047 * 2^52 := by rw [zero]; omega
    rw [if_pos sub, if_pos fit]
    rfl
  · rw [if_neg sub]
    have atLeast : 2^52 ≤ rounded.1 := by
      by_cases floor : quantum = -1074
      · omega
      · exact nonfloor floor
    by_cases carry : 2^53 ≤ rounded.1
    · have equal : rounded.1 = 2^53 := Nat.le_antisymm upper carry
      rw [if_pos carry]
      have same : (i * 2^52 + rounded.1 < 2047 * 2^52) ↔ quantum + 1076 < 2047 := by omega
      by_cases normal : quantum + 1076 < 2047
      · have noOverflow : ¬ quantum + 1076 ≥ 2047 := by omega
        rw [if_neg noOverflow, if_pos (same.mpr normal)]
        rfl
      · have overflow : quantum + 1076 ≥ 2047 := by omega
        rw [if_pos overflow, if_neg (normal ∘ same.mp)]
        rfl
    · rw [if_neg carry]
      have same : (i * 2^52 + rounded.1 < 2047 * 2^52) ↔ quantum + 1075 < 2047 := by omega
      by_cases normal : quantum + 1075 < 2047
      · have noOverflow : ¬ quantum + 1075 ≥ 2047 := by omega
        rw [if_neg noOverflow, if_pos (same.mpr normal)]
        rfl
      · have overflow : quantum + 1075 ≥ 2047 := by omega
        rw [if_pos overflow, if_neg (normal ∘ same.mp)]
        rfl

theorem roundPack_exact_units (negative : Bool) (m k : Nat) (nz : m ≠ 0) :
    let actual := roundPack binary64 0 negative m ((k : Int) - 1074)
    let expected := roundUnits negative (m * 2^k)
    actual.1 = expected.1 ∧ actual.2 = x86RoundFlags expected.2 := by
  let e := (k : Int) - 1074
  have bridge := dyadicUnitsRound negative m k
  have val := Libp2p.Decay.X86_64.roundPack_value negative m nz e
  have flags := roundPack_exact_unit_flags negative m nz e (by dsimp [e]; omega)
  have projection := independent_round_flags negative m nz e
  dsimp only at bridge flags projection ⊢
  refine ⟨val.trans bridge.1, ?_⟩
  rw [flags, ← projection]
  unfold x86RoundFlags
  rw [bridge.2.1, bridge.2.2.1]

end Libp2p.BehaviourPenalty.X86_64
