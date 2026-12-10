import Reference.VarintLength

namespace Libp2p.VarintLength

/-- Number of iterations left, bounded by the ten-byte u64 encoding budget. -/
def lengthAux : Nat → Nat → Nat
  | _, 0 => 0
  | n, fuel + 1 =>
      if n < 128 then 1 else 1 + lengthAux (n / 128) fuel

/-- The bounded counting recurrence gives the length of EthLib's bytes for every
    input and every fuel, including the exhausted-fuel case. -/
theorem lengthAux_eq_encodeAux_length (n fuel : Nat) :
    lengthAux n fuel = (EthLib.Networking.Encoding.Varint.encodeAux n fuel).length := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
      simp only [lengthAux, EthLib.Networking.Encoding.Varint.encodeAux,
        EthLib.Networking.Encoding.Varint.groupSize,
        EthLib.Networking.Encoding.Varint.payloadBits]
      split <;> simp_all [Nat.add_comm]

/-- The ten-step recurrence equals the pinned full-width encoding length. -/
theorem reference_eq_lengthAux (value : UInt64) :
    reference value = lengthAux value.toNat 10 := by
  simpa [reference, EthLib.Networking.Encoding.Varint.encode,
    EthLib.Networking.Encoding.Varint.maxLength] using
    (lengthAux_eq_encodeAux_length value.toNat 10).symm

end Libp2p.VarintLength
