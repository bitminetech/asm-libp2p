import Models.Handle
import Proofs.SlotReference
import Std.Tactic.BVDecide

namespace Libp2p.Handle

open Libp2p.Slot (TableKind recordOffset record_range recordOffset_word table_fields)

theorem expected_index (selection : Selection extent) (generation : BitVec 32) :
    expected selection generation = pack selection.index generation := by
  have positive : 0 < selection.table.kind.stride :=
    Nat.lt_of_lt_of_le (by decide) (table_fields selection.table.kind).2.2.2
  simp [expected, recordOffset, Nat.mul_div_cancel _ positive]

theorem scale_product (kind : TableKind) :
    BitVec.ofNat 37 (kind.stride * scale kind) = 32#37 := by
  cases kind <;> decide +kernel

theorem product_truncate (kind : TableKind) (index : Nat) :
    (BitVec.ofNat 64 (index * kind.stride) * BitVec.ofNat 64 (scale kind)).setWidth 37 =
      BitVec.ofNat 37 (32 * index) := by
  rw [← BitVec.ofNat_mul, BitVec.setWidth_ofNat_of_le (by decide : 37 ≤ 64),
    Nat.mul_assoc, BitVec.ofNat_mul, scale_product, Nat.mul_comm 32, BitVec.ofNat_mul]

theorem scaled_index (selection : Selection extent) :
    (scaled (BitVec.ofNat 64 (recordOffset selection.table selection.index))
      (BitVec.ofNat 64 selection.table.start)
      (BitVec.ofNat 64 (scale selection.table.kind))).extractLsb' 5 32 =
      BitVec.ofNat 32 selection.index := by
  rw [scaled, ← (recordOffset_word selection.table selection.valid selection.inside).1,
    BitVec.add_comm, BitVec.add_sub_cancel, ← BitVec.ofNat_mul]
  have low := product_truncate selection.table.kind selection.index
  have take (word : BitVec 64) : word.extractLsb' 5 32 =
      (word.setWidth 37).extractLsb' 5 32 := by bv_decide
  rw [take, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 32 * selection.index < 2^37 by have := selection.indexFits; omega),
    Nat.shiftRight_eq_div_pow]
  rw [show (2^5 : Nat) = 32 by decide, Nat.mul_div_cancel_left _ (by decide)]
  rfl

theorem machine_reference (selection : Selection extent) (header : BitVec 64) :
    machineValue (scaled (BitVec.ofNat 64 (recordOffset selection.table selection.index))
      (BitVec.ofNat 64 selection.table.start)
      (BitVec.ofNat 64 (scale selection.table.kind))) header =
      expected selection (header.setWidth 32) := by
  rw [machineValue, scaled_index, expected_index, pack]
  generalize BitVec.ofNat 32 selection.index = index
  bv_decide

end Libp2p.Handle
