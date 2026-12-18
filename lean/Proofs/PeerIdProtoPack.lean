import Models.PeerIdProtoPack
import Proofs.PeerIdProtoReference
import UpstreamSHA.Proofs.ARM64.ImportedPaddingFinish

namespace Libp2p.PeerIdProto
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

variable {before after : Memory} {p transcript : Word}

theorem Packed.sizeBound (packed : Packed before after p transcript) :
    (data before transcript).size ≤ 128 := by
  rw [data, data_length]; exact packed.bound

theorem Packed.bytes (packed : Packed before after p transcript)
    (i : Fin (material before transcript).bytes.size) :
    after.read8 (p + word ((material before transcript).offset + i.val)) =
      ((material before transcript).bytes.get! i.val).toBitVec := by
  have hi := i.isLt
  simp only [material, message_length, data, data_length] at hi
  change after.read8 (p + word (24 + i.val)) = _
  rw [packed.fresh _ (by omega) (by have := packed.bound; omega)]
  let f := fun j : Fin (lengthAt before transcript) =>
    UInt8.ofBitVec (before.read8 (transcript + word (24+j.val)))
  change _ = (Array.ofFn f)[i.val]!.toBitVec
  rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_ofFn]

end Libp2p.PeerIdProto
