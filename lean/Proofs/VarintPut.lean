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

/-- The low byte stored by the continuing loop is its low seven payload bits
    with the continuation bit set, independently of all higher bits. -/
theorem continued_store (value : BitVec 64) :
    ((value ||| 128).extractLsb' 0 8) =
      ((value.extractLsb' 0 8 &&& 127) ||| 128) := by
  bv_decide

/-- A terminating value is exactly represented by the stored low byte. -/
theorem final_store (value : BitVec 64) (h : value < 128) :
    (value.extractLsb' 0 8).zeroExtend 64 = value := by
  bv_decide

/-- The continued machine byte agrees with EthLib's radix-128 byte formula. -/
theorem continued_store_ethlib (value : BitVec 64) :
    ((value ||| 128).truncate 8) = BitVec.ofNat 8 (value.toNat % 128 + 128) := by
  have bits : ((value ||| 128).truncate 8) = (((value % 128) + 128).truncate 8) := by
    bv_decide
  apply BitVec.eq_of_toNat_eq
  rw [bits]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_umod, BitVec.toNat_ofNat]
  change ((value.toNat % 128 + 128) % (2^64)) % (2^8) =
    (value.toNat % 128 + 128) % (2^8)
  omega

end Libp2p.VarintPut
