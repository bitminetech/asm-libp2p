import Proofs.CopyRISCV64FramedTransfer

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

theorem byteValue (p : Placement) (t : Machine) (src : Address) :
    (extend_value true (mappedBytes (p.view t) src 1)).truncate 8 = (p.view t).byteAt src := by
  change (extend_value true ((p.view t).byteAt src)).truncate 8 = (p.view t).byteAt src
  generalize (p.view t).byteAt src = byte
  unfold extend_value zero_extend Sail.BitVec.zeroExtend
  bv_decide

theorem virtualByteWrite (p : Placement) (t : Machine) (src dst a : Address)
    (noAlias : p.physical dst = p.physical a → dst = a) :
    (p.view (patchByte t (p.physical dst) ((extend_value true (mappedBytes (p.view t) src 1)).truncate 8))).byteAt a =
      if a = dst then (p.view t).byteAt src else (p.view t).byteAt a := by
  rw [byteValue]
  split <;> rename_i eq
  · subst a
    exact p.view_insert_same _ _ _
  · exact p.view_insert_other _ _ _ _ (fun alias => eq (noAlias alias).symm)

set_option maxHeartbeats 800000 in
theorem wordLane (mapping : LinuxMapping) (src : Address) (i : Fin 8) :
    ((extend_value false (mappedBytes mapping src 8) >>> (8 * i.val)).setWidth 8) =
      mapping.byteAt (src + BitVec.ofNat 64 i.val) := by
  have getRead : extend_value false (mappedBytes mapping src 8) = mappedBytes mapping src 8 := by
    generalize mappedBytes mapping src 8 = bytes
    unfold extend_value sign_extend Sail.BitVec.signExtend
    bv_decide
  rw [getRead]
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    simp only [Fin.ext_iff]
    omega
  clear getRead
  let packed := mapping.byteAt (src + 7#64) +++ mapping.byteAt (src + 6#64) +++
    mapping.byteAt (src + 5#64) +++ mapping.byteAt (src + 4#64) +++
    mapping.byteAt (src + 3#64) +++ mapping.byteAt (src + 2#64) +++
    mapping.byteAt (src + 1#64) +++ mapping.byteAt src
  rcases casesI with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [mappedBytes, BitVec.add_assoc]
  · change (packed >>> 0).setWidth 8 = mapping.byteAt (src + 0#64)
    rw [BitVec.add_zero]
    dsimp only [packed]
    bv_decide
  · change (packed >>> 8).setWidth 8 = mapping.byteAt (src + 1#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 16).setWidth 8 = mapping.byteAt (src + 2#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 24).setWidth 8 = mapping.byteAt (src + 3#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 32).setWidth 8 = mapping.byteAt (src + 4#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 40).setWidth 8 = mapping.byteAt (src + 5#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 48).setWidth 8 = mapping.byteAt (src + 6#64)
    dsimp only [packed]
    bv_decide
  · change (packed >>> 56).setWidth 8 = mapping.byteAt (src + 7#64)
    dsimp only [packed]
    bv_decide

theorem virtualWordOutside (p : Placement) (t : Machine) (src dst address : Address)
    (apart : ∀ i < 8, p.physical dst + BitVec.ofNat 64 i ≠ p.physical address) :
    (p.view (patchWord t (p.physical dst) (extend_value false (mappedBytes (p.view t) src 8)))).byteAt address =
      (p.view t).byteAt address := by
  let value := extend_value false (mappedBytes (p.view t) src 8)
  have far (indices : List Nat) (state : Machine)
      (bound : ∀ i ∈ indices, i < 8) :
      (p.view (indices.foldl (fun m i => patchByte m (p.physical dst + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state)).byteAt address = (p.view state).byteAt address := by
    induction indices generalizing state with
    | nil => rfl
    | cons i remaining ih =>
      rw [List.foldl_cons, ih _ (fun j hj => bound j (by simp [hj]))]
      have neq := apart i (bound i (by simp))
      have keys : (p.physical dst + BitVec.ofNat 64 i).toNat ≠ (p.physical address).toNat :=
        fun h => neq (BitVec.eq_of_toNat_eq h)
      change ((state.mem.insert (p.physical dst + BitVec.ofNat 64 i).toNat
        ((value >>> (8 * i)).setWidth 8))[(p.physical address).toNat]?).getD 0 =
        (state.mem[(p.physical address).toNat]?).getD 0
      simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg keys]
  exact far (List.range 8) _ (by intro i hi; simpa using hi)

end Libp2p.Copy.RISCV64
