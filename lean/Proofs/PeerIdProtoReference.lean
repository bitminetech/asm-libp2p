import Reference.PeerIdProto
namespace Libp2p.PeerIdProto

open EthLib.Networking.Encoding

@[simp] theorem message_length (data : ByteArray) :
    (message data).bytes.size = data.size := rfl

@[simp] theorem data_length (r : Word → BitVec 8) (p : Word) (n : Nat) :
    (dataAt r p n).size = n := Array.size_ofFn

theorem layout (data : ByteArray) (ok : data.size ≤ 128) :
    (message data).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 152 ∧ data.size ≤ 152 - 24
  omega

theorem short_varint (n : Nat) (h : n ≤ 42) :
    Varint.encode (UInt64.ofNat n) = [UInt8.ofNat n] := by
  have v : (UInt64.ofNat n).toNat = n := by
    change n % 2^64 = n
    exact Nat.mod_eq_of_lt (by omega)
  unfold Varint.encode
  rw [v]
  change Varint.encodeAux n (9+1) = _
  rw [Varint.encodeAux, if_pos (show n < Varint.groupSize by change n < 128; omega)]

theorem conformance : ReferenceConformance := by
  intro data ok
  have length : data.size < 2 ^ 61 := by omega
  refine ⟨?_, ?_, EthLib.Cryptography.Hash.Sha256.hash32_eq_spec _ length⟩
  · by_cases small : data.size ≤ 42
    · simp only [reference, if_pos small, short_varint data.size small,
        show Varint.encode 0 = [0] by decide +kernel]
      rfl
    · have n : (EthLib.Base.packBytes (digest data)).size = 32 :=
        (digest data).size_toArray
      simp only [reference, if_neg small, n, show Varint.encode 18 = [18] by decide +kernel,
        show Varint.encode (UInt64.ofNat 32) = [32] by decide +kernel]
      rfl
  · unfold Crypto.Reference.sha256 Crypto.Reference.digest
    simp only [message, if_neg (Nat.not_le_of_lt length)]
    rfl

theorem output_of_digest {data : ByteArray} {read : Word → BitVec 8} {out : Word}
    (ok : data.size ≤ 128)
    (h : (Vector.ofFn fun i : Fin 32 => read (out + word i.val)) =
        (Crypto.Reference.sha256 (message data)).2.map UInt8.toBitVec) :
    DigestMatches read out data := by
  intro i
  rw [(conformance data ok).2.1] at h
  simpa only [Vector.getElem_ofFn, Vector.getElem_map] using
    congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) h

theorem sha_status (data : ByteArray) (ok : data.size ≤ 128) :
    (Crypto.Reference.sha256 (message data)).1 = 0 := by
  rw [(conformance data ok).2.1]

end Libp2p.PeerIdProto
