import Reference.VarintPut
import Std.Tactic

namespace Libp2p.VarintPut

/-- The bounded EthLib recursion never emits more bytes than its fuel. -/
theorem encodeAux_length_le (n fuel : Nat) :
    (EthLib.Networking.Encoding.Varint.encodeAux n fuel).length ≤ fuel := by
  induction fuel generalizing n with
  | zero => simp [EthLib.Networking.Encoding.Varint.encodeAux]
  | succ fuel ih =>
      simp only [EthLib.Networking.Encoding.Varint.encodeAux]
      split
      · simp
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih _)

/-- The fixed output's sixteen-byte field always accommodates the reference. -/
theorem reference_length_le (value : UInt64) : (reference value).length ≤ 10 := by
  simpa [reference, EthLib.Networking.Encoding.Varint.encode,
    EthLib.Networking.Encoding.Varint.maxLength] using encodeAux_length_le value.toNat 10

/-- A positive fuel budget always emits at least one byte. -/
theorem encodeAux_nonempty (n fuel : Nat) :
    EthLib.Networking.Encoding.Varint.encodeAux n (fuel + 1) ≠ [] := by
  simp only [EthLib.Networking.Encoding.Varint.encodeAux]
  split <;> simp

theorem reference_nonempty (value : UInt64) : reference value ≠ [] := by
  simpa [reference, EthLib.Networking.Encoding.Varint.encode,
    EthLib.Networking.Encoding.Varint.maxLength] using encodeAux_nonempty value.toNat 9

end Libp2p.VarintPut
