import EthLib.Networking.Encoding.Uvarint

namespace Libp2p.VarintLength

/-- The byte length of the full-width unsigned protobuf varint. -/
def reference (value : UInt64) : Nat :=
  (EthLib.Networking.Encoding.Varint.encode value).length

/-- On the unsigned-varint domain, the reference is also the length of the
    multiformats encoder. The encoder's restriction is below 2^63. -/
theorem reference_eq_uvarint (value : UInt64) :
    reference value = (EthLib.Networking.Encoding.Uvarint.encode value.toNat).length := by
  simp [reference, EthLib.Networking.Encoding.Uvarint.encode]

example : reference 0 = 1 := by decide
example : reference 127 = 1 := by decide
example : reference 128 = 2 := by decide
example : reference 18446744073709551615 = 10 := by decide

end Libp2p.VarintLength
