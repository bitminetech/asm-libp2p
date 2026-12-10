import Reference.YamuxHeader
import Proofs.YamuxBytes

namespace Libp2p.YamuxHeader

/-- The EthLib-derived header equals the big-endian bit-vector byte digits. -/
theorem header_bitvec (kind : UInt8) (flags : UInt16) (streamId length : UInt32) :
    (encode kind flags streamId length).map UInt8.toBitVec =
      [0, kind.toBitVec] ++ Bytes.encode (BitVec.ofNat 64 flags.toNat) 2 ++
      Bytes.encode (BitVec.ofNat 64 streamId.toNat) 4 ++ Bytes.encode (BitVec.ofNat 64 length.toNat) 4 := by
  have f : flags.toNat < 2 ^ 64 := by have h := flags.toNat_lt; omega
  have i : streamId.toNat < 2 ^ 64 := by have h := streamId.toNat_lt; omega
  have l : length.toNat < 2 ^ 64 := by have h := length.toNat_lt; omega
  simp only [encode, List.map_append, List.map_cons, List.map_nil]
  rw [← Bytes.ethlibEncode_eq_encode, ← Bytes.ethlibEncode_eq_encode, ← Bytes.ethlibEncode_eq_encode]
  simp [Bytes.ethlibEncode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt f, Nat.mod_eq_of_lt i, Nat.mod_eq_of_lt l]

end Libp2p.YamuxHeader
