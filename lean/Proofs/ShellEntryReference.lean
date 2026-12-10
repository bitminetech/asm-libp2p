import Reference.ShellEntry
import Proofs.ShellSizeReference

namespace Libp2p.ShellEntry

theorem extent (capacity buffer : Nat) :
    ShellSize.contextBytes capacity buffer = entries capacity + capacity * stride buffer := rfl

theorem slot_in_extent (params : ShellSize.Params) (handle : BitVec 64)
    (valid : ShellSize.valid params) (present : index handle < params.capacity.toNat) :
    let result := offset params.capacity.toNat params.buffer.toNat handle
    0 < result ∧ result % 8 = 0 ∧
      result + stride params.buffer.toNat ≤
        ShellSize.contextBytes params.capacity.toNat params.buffer.toNat ∧
      ShellSize.contextBytes params.capacity.toNat params.buffer.toNat < 2 ^ 64 := by
  simp only [offset, present, if_true]
  constructor
  · unfold entries fixedBytes
    omega
  constructor
  · unfold entries stride fixedBytes
    rw [Nat.mul_add (index handle), ← Nat.mul_assoc (index handle) 8,
      Nat.mul_comm (index handle) 8, Nat.mul_assoc, Nat.mul_comm (index handle) 32]
    omega
  constructor
  · rw [extent, Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ present) _
  · exact ShellSize.contextBytes_fits params valid

theorem reference_absent (params : ShellSize.Params) (handle : BitVec 64)
    (absent : params.capacity.toNat ≤ index handle) :
    reference params handle = (0, 0) := by
  simp [reference, offset, Nat.not_lt.mpr absent]

theorem reference_generation_irrelevant (params : ShellSize.Params) (a b : BitVec 64)
    (sameIndex : index a = index b) : reference params a = reference params b := by
  simp [reference, offset, sameIndex]

def packedOffset (capacity entryBase slotStride handle : BitVec 64) : BitVec 64 :=
  if index handle < capacity.toNat then entryBase + BitVec.ofNat 64 (index handle) * slotStride
  else 0

theorem packedOffset_eq (params : ShellSize.Params) (handle : BitVec 64) :
    packedOffset params.capacity (BitVec.ofNat 64 (entries params.capacity.toNat))
      (BitVec.ofNat 64 (stride params.buffer.toNat)) handle = (reference params handle).2 := by
  by_cases h : index handle < params.capacity.toNat <;>
    simp [packedOffset, reference, offset, h, BitVec.ofNat_add, BitVec.ofNat_mul]

@[simp] theorem mask_index (h : BitVec 64) :
    (h &&& 0xffffffff#64).toNat = index h := by
  have eq : h &&& 0xffffffff#64 = (h.setWidth 32).setWidth 64 := by bv_decide
  rw [eq]
  simp [index, BitVec.toNat_setWidth]
  omega

@[simp] theorem masked_nat (h : BitVec 64) :
    h.toNat &&& 4294967295 = index h := by
  simpa using mask_index h

theorem mask_word (h : BitVec 64) :
    h &&& 0xffffffff#64 = BitVec.ofNat 64 (index h) := by
  apply BitVec.eq_of_toNat_eq
  rw [mask_index]
  have bound : index h < 2 ^ 64 := by
    unfold index
    have := Nat.mod_lt h.toNat (by decide : 0 < 2 ^ 32)
    omega
  simpa using (Nat.mod_eq_of_lt bound).symm

end Libp2p.ShellEntry
