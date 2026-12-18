import Reference.Reseed

namespace Libp2p.Reseed

@[simp] theorem payload_length (key entropy : Block) : (payload key entropy).size = 64 := by
  change (key ++ entropy).toArray.size = 64
  exact (key ++ entropy).size_toArray

@[simp] theorem message_length (key entropy : Block) : (message key entropy).bytes.size = 64 :=
  payload_length key entropy

theorem layout (key entropy : Block) : (message key entropy).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [message_length]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ 64 ≤ 88 - 24
  decide

theorem payload_byte (key entropy : Block) (i : Nat) (hi : i < 64) :
    (message key entropy).bytes.get! i =
      if h : i < 32 then key[i] else entropy[i-32] := by
  change (key ++ entropy).toArray[i]! = _
  rw [getElem!_pos _ _ (by simpa only [Vector.size_toArray] using hi),
    Vector.getElem_toArray, Vector.getElem_append]

theorem block_byte (read : Word → BitVec 8) (base : Word) (i : Nat) (hi : i < 32) :
    (blockAt read base)[i].toBitVec = read (base + word i) := by
  simp only [blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem conformance : ReferenceConformance := by
  intro key entropy
  have length : (payload key entropy).size < 2 ^ 61 := by rw [payload_length]; decide
  refine ⟨?_, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ length⟩
  unfold Crypto.Reference.sha256 Crypto.Reference.digest
  simp only [message, reference, if_neg (Nat.not_le_of_lt length)]

theorem output_of_digest {key entropy : Block} {read : Word → BitVec 8} {out : Word}
    (h : (Vector.ofFn fun i : Fin 32 => read (out + word i.val)) =
        (Crypto.Reference.sha256 (message key entropy)).2.map UInt8.toBitVec) :
    OutputMatches read out key entropy := by
  intro i
  rw [(conformance key entropy).1] at h
  simpa only [Vector.getElem_ofFn, Vector.getElem_map] using
    congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) h

end Libp2p.Reseed
