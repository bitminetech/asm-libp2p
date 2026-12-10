import EthLib.Networking.Encoding.Protobuf
import Reference.MplexHeader
import Models.PBVarint

namespace Libp2p.PBVarint

open EthLib.Networking.Encoding.Protobuf

/-- The tag uses the encoder's full UInt64 modulo semantics for every field word. -/
def key (field : UInt64) : UInt64 :=
  UInt64.ofNat (field.toNat * 8)

def wire (field value : UInt64) : List UInt8 :=
  encodeRecord ⟨field.toNat, .varint value⟩

def reference (encodedKey value : UInt64) : List UInt8 × UInt64 :=
  (MplexHeader.record encodedKey ++ MplexHeader.record value, 0)

def Output (read : BitVec 64 → BitVec 8) (out : BitVec 64) (encodedKey value : UInt64) : Prop :=
  ∀ i < 48, read (out + BitVec.ofNat 64 i) = ((reference encodedKey value).1[i]?.getD 0).toBitVec

theorem key_eq_shift (field : UInt64) : (key field).toBitVec = callerKey field.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp [key, callerKey, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

theorem key_bytes (field : UInt64) :
    VarintPut.reference (key field) = encodeKey field.toNat 0 := by
  simp [VarintPut.reference, encodeKey, key]

theorem key_matches_caller (field : UInt64) :
    VarintPut.reference (UInt64.ofBitVec (callerKey field.toBitVec)) = encodeKey field.toNat 0 := by
  rw [← key_eq_shift, UInt64.ofBitVec_toBitVec, key_bytes]

theorem wire_eq_varints (field value : UInt64) :
    wire field value = VarintPut.reference (key field) ++ VarintPut.reference value := by
  simp [wire, encodeRecord, encodeKey, encodeValue, Value.wireType, key, VarintPut.reference]

/-- The two output counts select exactly the reference's wire bytes. -/
theorem caller_wire (field value : UInt64) :
    let result := (reference (key field) value).1
    ((result.take 24).drop 8).take (VarintPut.reference (key field)).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference value).length =
      wire field value := by
  rw [wire_eq_varints]
  exact MplexHeader.caller_wire (key field) value

def WireClaim : Prop :=
  (∀ field : UInt64, VarintPut.reference (UInt64.ofBitVec (callerKey field.toBitVec)) =
    encodeKey field.toNat 0) ∧
  (∀ field value, let result := (reference (key field) value).1
    ((result.take 24).drop 8).take (VarintPut.reference (key field)).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference value).length = wire field value)

theorem wire_claim : WireClaim := ⟨key_matches_caller, caller_wire⟩

example : wire 0 0 = [0, 0] := by decide +kernel
example : wire 15 127 = [120, 127] := by decide +kernel
example : wire 16 128 = [128, 1, 128, 1] := by decide +kernel
example : wire 536870911 300 = [248, 255, 255, 255, 15, 172, 2] := by decide +kernel
example : wire 2305843009213693952 0 = [0, 0] := by decide +kernel
example : wire 18446744073709551615 18446744073709551615 =
    [248, 255, 255, 255, 255, 255, 255, 255, 255, 1,
     255, 255, 255, 255, 255, 255, 255, 255, 255, 1] := by decide +kernel

end Libp2p.PBVarint
