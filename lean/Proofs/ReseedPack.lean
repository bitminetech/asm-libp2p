import Models.ReseedPack
import Proofs.ReseedReference
import UpstreamSHA.Proofs.ARM64.ImportedPaddingFinish

namespace Libp2p.Reseed
open Arm64

set_option maxHeartbeats 4000000 in
theorem readByte (m : Memory) (a : Word) (j : Fin 8) :
    (m.read64 a).extractLsb' (8 * j.val) 8 = m.read8 (a + word j.val) := by
  rcases j with ⟨j,hj⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases j <;> interval_cases i <;>
    simp only [Memory.read64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  all_goals simp (config := { decide := true }) [word]

theorem copyBlock {before after : Memory} {p input : Word} {offset : Nat}
    (stored : ∀ i : Fin 4,
      after.read64 (p + word (offset + 8*i.val)) = before.read64 (input + word (8*i.val)))
    (j : Nat) (hj : j < 32) :
    after.read8 (p + word (offset + j)) = before.read8 (input + word j) := by
  let lane : Fin 4 := ⟨j / 8, by omega⟩
  let byte : Fin 8 := ⟨j % 8, by omega⟩
  have h := congrArg (fun v : Word => v.extractLsb' (8 * byte.val) 8) (stored lane)
  simp only [readByte, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  have eq : 8 * lane.val + byte.val = j := Nat.div_add_mod j 8
  simpa only [Nat.add_assoc, eq] using h

theorem Packed.bytes {before after : Memory} {p key entropy : Word}
    (packed : Packed before after p key entropy)
    (i : Fin (material before key entropy).bytes.size) :
    after.read8 (p + word ((material before key entropy).offset + i.val)) =
      ((material before key entropy).bytes.get! i.val).toBitVec := by
  have hi := i.isLt
  change i.val < (message _ _).bytes.size at hi
  rw [message_length] at hi
  change after.read8 (p + word (24 + i.val)) = _
  unfold material
  rw [payload_byte _ _ _ hi]
  split
  · rename_i h
    rw [block_byte]
    exact copyBlock packed.previous i.val h
  · rename_i h
    rw [block_byte]
    rw [show 24 + i.val = 56 + (i.val - 32) by omega]
    exact copyBlock packed.fresh (i.val-32) (by omega)

end Libp2p.Reseed
