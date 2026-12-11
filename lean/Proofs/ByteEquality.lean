import Reference.ByteEquality

namespace Libp2p.ByteEquality

def prefixDifference (left right : Nat → BitVec 8) : Nat → BitVec 8
  | 0 => 0
  | n + 1 => prefixDifference left right n ||| (left n ^^^ right n)

theorem prefixDifference_zero_iff (left right : Nat → BitVec 8) (n : Nat) :
    prefixDifference left right n = 0#8 ↔ ∀ i < n, left i = right i := by
  induction n with
  | zero => simp [prefixDifference]
  | succ n ih =>
      change (prefixDifference left right n ||| (left n ^^^ right n)) = 0#8 ↔ _
      rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, ih]
      constructor
      · rintro ⟨earlier, last⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lower | eq
        · exact earlier i lower
        · simpa only [eq] using last
      · intro all
        exact ⟨fun i hi => all i (by omega), all n (by omega)⟩

theorem readBytes_eq_iff (left right : ByteArray) (l r n : Nat)
    (hl : l + n ≤ left.size) (hr : r + n ≤ right.size) :
    EthLib.Base.readBytes left l n hl = EthLib.Base.readBytes right r n hr ↔
      ∀ (i : Nat) (hi : i < n), left[l + i]'(by omega) = right[r + i]'(by omega) := by
  constructor
  · intro equal i hi
    have atIndex := congrArg (fun (v : Vector UInt8 n) => v[i]) equal
    simpa only [EthLib.Base.readBytes, Vector.getElem_ofFn] using atIndex
  · intro equal
    apply Vector.ext
    intro i hi
    simpa only [EthLib.Base.readBytes, Vector.getElem_ofFn] using equal i hi

theorem valid_iff_subtract (j : Job) :
    j.Valid ↔ j.leftOffset ≤ j.leftExtent ∧ j.count ≤ j.leftExtent - j.leftOffset ∧
      j.rightOffset ≤ j.rightExtent ∧ j.count ≤ j.rightExtent - j.rightOffset := by
  unfold Job.Valid
  omega

theorem evaluate_valid (j : Job) (left right : ByteArray)
    (hl : left.size = j.leftExtent) (hr : right.size = j.rightExtent) (h : j.Valid)
    (l r : Nat → BitVec 8)
    (leftRead : ∀ (i : Nat) (hi : i < j.count),
      l i = (left[j.leftOffset + i]'(by have := h.1; omega)).toBitVec)
    (rightRead : ∀ (i : Nat) (hi : i < j.count),
      r i = (right[j.rightOffset + i]'(by have := h.2; omega)).toBitVec) :
    evaluate j left right hl hr = some (decide (prefixDifference l r j.count = 0#8)) := by
  unfold evaluate
  rw [dif_pos h]
  congr 1
  have pointwise :
      EthLib.Base.readBytes left j.leftOffset j.count (hl ▸ h.1) =
        EthLib.Base.readBytes right j.rightOffset j.count (hr ▸ h.2) ↔
      prefixDifference l r j.count = 0#8 := by
    rw [readBytes_eq_iff, prefixDifference_zero_iff]
    constructor
    · intro equal i hi
      rw [leftRead i hi, rightRead i hi, equal i hi]
    · intro equal i hi
      apply UInt8.toBitVec_inj.mp
      simpa only [leftRead i hi, rightRead i hi] using equal i hi
  by_cases e : prefixDifference l r j.count = 0#8
  · simp only [pointwise.mpr e, e, decide_true]
  · simp only [mt pointwise.mp e, e, decide_false]

end Libp2p.ByteEquality
