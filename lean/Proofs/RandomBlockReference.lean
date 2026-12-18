import Reference.RandomBlock

namespace Libp2p.RandomBlock

@[simp] theorem payload_length (seed : Seed) : (payload seed).size = 40 := by
  change (seed).toArray.size = 40
  exact (seed).size_toArray

@[simp] theorem message_length (seed : Seed) : (message seed).bytes.size = 40 :=
  payload_length seed

theorem layout (seed : Seed) : (message seed).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [message_length]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 64 ∧ 40 ≤ 64 - 24
  decide

theorem seed_byte (read : Word → BitVec 8) (base : Word) (i : Nat) (hi : i < 40) :
    ((message (seedAt read base)).bytes.get! i).toBitVec = read (base + word i) := by
  change ((seedAt read base).toArray[i]!).toBitVec = _
  rw [getElem!_pos _ _ (by simpa using hi), Vector.getElem_toArray]
  simp only [seedAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem conformance : ReferenceConformance := by
  intro seed
  have length : (payload seed).size < 2 ^ 61 := by rw [payload_length]; decide
  refine ⟨?_, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ length⟩
  unfold Crypto.Reference.sha256 Crypto.Reference.digest
  simp only [message, reference, if_neg (Nat.not_le_of_lt length)]

theorem output_of_digest {seed : Seed} {read : Word → BitVec 8} {out : Word}
    (h : (Vector.ofFn fun i : Fin 32 => read (out + word i.val)) =
        (Crypto.Reference.sha256 (message seed)).2.map UInt8.toBitVec) :
    OutputMatches read out seed := by
  intro i
  rw [(conformance seed).1] at h
  simpa only [Vector.getElem_ofFn, Vector.getElem_map] using
    congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) h

end Libp2p.RandomBlock
