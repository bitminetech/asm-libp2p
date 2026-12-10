import EthLib.Networking.Encoding.Uvarint

namespace Libp2p.VarintPut

/-- The bytes written for a full-width input by the pinned EthLib encoder. -/
def reference (value : UInt64) : List UInt8 :=
  EthLib.Networking.Encoding.Varint.encode value

/-- The unsigned-varint encoder uses the same bytes. Its specified domain is
    below 2^63; the underlying encoder also defines the tenth-byte case. -/
theorem reference_eq_uvarint (value : UInt64) :
    reference value = EthLib.Networking.Encoding.Uvarint.encode value.toNat := by
  simp [reference, EthLib.Networking.Encoding.Uvarint.encode]

example : reference 0 = [0] := by decide
example : reference 127 = [127] := by decide
example : reference 128 = [128, 1] := by decide
example : reference 300 = [172, 2] := by decide
example : reference 18446744073709551615 =
    [255, 255, 255, 255, 255, 255, 255, 255, 255, 1] := by decide

end Libp2p.VarintPut
