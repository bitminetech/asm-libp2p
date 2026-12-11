import Reference.SeenArgsKeep

namespace Libp2p.SeenArgsKeep

theorem reference_slots (h : Header) :
    (reference h).slots = h.capacity + h.capacity := by
  apply BitVec.eq_of_toNat_eq
  simp [reference, BitVec.toNat_add]
  omega

theorem index_bounds (h : Header) (extent : Nat) (valid : Capacity h extent) :
    let result := reference h
    result.indexOffset = h.indexOffset ∧ result.indexOffset.toNat % 8 = 0 ∧
    result.slots.toNat = 2 * h.capacity.toNat ∧
    2 ≤ result.slots.toNat ∧ result.slots.toNat ≤ 33554432 ∧
    result.indexOffset.toNat + 4 * result.slots.toNat ≤ extent := by
  obtain ⟨minimum, maximum, aligned, fits⟩ := valid
  have width : 2 * h.capacity.toNat < 2 ^ 64 := by omega
  simp only [reference, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, true_and]
  omega

end Libp2p.SeenArgsKeep
