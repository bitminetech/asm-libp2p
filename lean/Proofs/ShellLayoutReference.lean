import Reference.ShellLayout
import Init.Omega
import Std.Tactic.BVDecide

namespace Libp2p.ShellLayout

theorem contextBytes_fits (params : Params) (h : valid params) :
    contextBytes params.capacity.toNat params.buffer.toNat < 2 ^ 64 := by
  obtain ⟨_, capacity, _, buffer⟩ := h
  have rounded : (params.buffer.toNat + 7) / 8 ≤ 134217728 := by omega
  have entry : 32 + 8 * ((params.buffer.toNat + 7) / 8) ≤ 1073741856 := by omega
  have entries := Nat.mul_le_mul capacity entry
  dsimp [contextBytes, ShellSize.contextBytes]
  omega

theorem contextBytes_aligned (capacity buffer : Nat) :
    contextBytes capacity buffer % 8 = 0 := by
  dsimp [contextBytes, ShellSize.contextBytes]
  rw [Nat.mul_add capacity, Nat.mul_comm capacity 32, ← Nat.mul_assoc capacity 8,
    Nat.mul_comm capacity 8, Nat.mul_assoc]
  omega

theorem valid_iff (p : Params) :
    valid p ↔ p.capacity ≠ 0#64 ∧ ¬ 65536 < p.capacity.toNat ∧
      ¬ p.buffer.toNat < 4096 ∧ ¬ 1073741824 < p.buffer.toNat := by
  have zero : p.capacity.toNat = 0 ↔ p.capacity = 0#64 := by
    constructor
    · intro h
      exact BitVec.eq_of_toNat_eq h
    · intro h
      simp [h]
  unfold valid ShellSize.valid
  simp only [ne_eq, ← zero]
  omega

def packedSize (p : Params) : BitVec 64 :=
  let aligned := (p.buffer + 7#64) &&& 0xfffffffffffffff8#64
  264#64 + (24#64 + p.capacity) * 16#64 + p.capacity * (32#64 + aligned)

private theorem alignmentMaskBit :
    ∀ i : Fin 64, (0xfffffffffffffff8#64).getLsbD i.val = decide (3 ≤ i.val) := by
  decide +kernel

theorem rounded_eq (p : Params) (validInput : valid p) :
    rounded p = BitVec.ofNat 64 (8 * ((p.buffer.toNat + 7) / 8)) := by
  have bufferBound := validInput.2.2.2
  have noWrap : p.buffer.toNat + 7 < 2 ^ 64 := by omega
  have mask (b : BitVec 64) : b &&& 0xfffffffffffffff8#64 = (b >>> 3) <<< 3 := by
    apply BitVec.eq_of_getElem_eq
    intro i bound
    have constant : (0xfffffffffffffff8#64)[i] = decide (3 ≤ i) := by
      simpa only [BitVec.getLsbD_eq_getElem (h := bound)] using alignmentMaskBit ⟨i, bound⟩
    rw [BitVec.getElem_and, constant, BitVec.getElem_shiftLeft]
    by_cases large : 3 ≤ i
    · have indexBound : i - 3 < 64 := by omega
      rw [← BitVec.getLsbD_eq_getElem (h := indexBound), BitVec.getLsbD_ushiftRight]
      simp [large, Nat.not_lt.mpr large, BitVec.getLsbD_eq_getElem (h := bound)]
    · simp [large, Nat.lt_of_not_ge large]
  have round : (p.buffer + 7#64) &&& 0xfffffffffffffff8#64 =
      BitVec.ofNat 64 (8 * ((p.buffer.toNat + 7) / 8)) := by
    rw [mask]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_add,
      Nat.mod_eq_of_lt noWrap, BitVec.toNat_ofNat]
    simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm]
  exact round

theorem fields_eq (p : Params) (h : valid p) :
    let aligned := 8 * ((p.buffer.toNat + 7) / 8)
    fields p = some ([contextBytes p.capacity.toNat p.buffer.toNat, p.capacity.toNat,
      aligned, aligned + 32, 264, (p.capacity.toNat + 24) * 16 + 264].map (BitVec.ofNat 64)) := by
  simp only [fields, reference, h, if_true, List.map_cons, List.map_nil, stride,
    entriesOffset, pollOffset, rounded_eq p h, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem packedSize_eq (p : Params) (validInput : valid p) :
    packedSize p = BitVec.ofNat 64 (contextBytes p.capacity.toNat p.buffer.toNat) := by
  have round := rounded_eq p validInput
  unfold rounded at round
  simp only [packedSize, round, contextBytes, ShellSize.contextBytes, BitVec.ofNat_add, BitVec.ofNat_mul,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change 264#64 + (24#64 + p.capacity) * 16#64 +
      p.capacity * (32#64 + 8#64 * BitVec.ofNat 64 ((p.buffer.toNat + 7) / 8)) =
    264#64 + 16#64 * (24#64 + p.capacity) +
      p.capacity * (32#64 + 8#64 * BitVec.ofNat 64 ((p.buffer.toNat + 7) / 8))
  rw [BitVec.mul_comm (24#64 + p.capacity) 16#64]

end Libp2p.ShellLayout
