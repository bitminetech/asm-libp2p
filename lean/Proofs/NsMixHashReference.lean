import Reference.NsMixHash

namespace Libp2p.NsMixHash
open EthLib.Networking.Noise

@[simp] theorem payload_length (key : Block) (data : ByteArray) :
    (payload key data).size = 32 + data.size := by
  unfold payload
  rw [ByteArray.size_append]
  exact congrArg (· + data.size) key.size_toArray

@[simp] theorem message_length (key : Block) (data : ByteArray) :
    (message key data).bytes.size = 32 + data.size := payload_length _ _

@[simp] theorem data_length (r : Word → BitVec 8) (p : Word) (n : Nat) :
    (dataAt r p n).size = n := Array.size_ofFn

theorem layout (key : Block) (data : ByteArray) (ok : data.size ≤ 65536) :
    (message key data).WellFormed := by
  unfold Crypto.Reference.ByteList.WellFormed
  rw [message_length]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 65592 ∧ 32 + data.size ≤ 65592 - 24
  omega

theorem payload_byte (key : Block) (r : Word → BitVec 8) (p : Word) (n i : Nat) (hi : i < 32+n) :
    ((message key (dataAt r p n)).bytes.get! i).toBitVec =
      if h : i < 32 then key[i].toBitVec else r (p + word (24+i)) := by
  let f := fun j : Fin n => UInt8.ofBitVec (r (p + word (56+j.val)))
  have get (b : ByteArray) : b.get! i = b.data[i]! := by cases b; rfl
  rw [get]
  unfold message payload
  dsimp only
  rw [ByteArray.data_append]
  change (key.toArray ++ Array.ofFn f)[i]!.toBitVec = _
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_append]
  split
  · rename_i h
    rw [dif_pos (by simpa using h)]; rfl
  · rename_i h
    have hn : ¬i < 32 := by simpa using h
    rw [dif_neg hn,Array.getElem_ofFn]
    simp only [f, Vector.size_toArray,show 56+(i-32) = 24+i by omega]

theorem block_byte (read : Word → BitVec 8) (base : Word) (i : Nat) (hi : i < 32) :
    (blockAt read base)[i].toBitVec = read (base + word i) := by
  simp only [blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem conformance : ReferenceConformance := by
  intro state data ok
  have length : (payload state.hash.bytes data).size < 2 ^ 61 := by rw [payload_length]; omega
  refine ⟨rfl, ?_, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ length⟩
  unfold Crypto.Reference.sha256 Crypto.Reference.digest
  simp only [message, if_neg (Nat.not_le_of_lt length)]
  rfl

theorem output_of_digest {key : Block} {data : ByteArray} {read : Word → BitVec 8} {out : Word}
    (ok : data.size ≤ 65536)
    (h : (Vector.ofFn fun i : Fin 32 => read (out + word i.val)) =
        (Crypto.Reference.sha256 (message key data)).2.map UInt8.toBitVec) :
    OutputMatches read out key data := by
  intro i
  have eq : Crypto.Reference.sha256 (message key data) = (0, reference key data) :=
    (conformance { initializeSymmetric with hash := ⟨key⟩ } data ok).2.1
  rw [eq] at h
  simpa only [Vector.getElem_ofFn, Vector.getElem_map] using
    congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) h

theorem sha_status (key : Block) (data : ByteArray) (ok : data.size ≤ 65536) :
    (Crypto.Reference.sha256 (message key data)).1 = 0 := by
  have eq : Crypto.Reference.sha256 (message key data) = (0, reference key data) :=
    (conformance { initializeSymmetric with hash := ⟨key⟩ } data ok).2.1
  rw [eq]

end Libp2p.NsMixHash
