import Models.PBHead
import Reference.PBVarint

namespace Libp2p.PBHead

open EthLib.Networking.Encoding.Protobuf

def key (field : UInt64) : UInt64 :=
  UInt64.ofNat (field.toNat * 8 + 2)

def wire (field length : UInt64) : List UInt8 :=
  encodeKey field.toNat 2 ++ EthLib.Networking.Encoding.Varint.encode length

abbrev reference := PBVarint.reference
abbrev Output := PBVarint.Output

theorem key_matches_caller (field : UInt64) :
    VarintPut.reference (UInt64.ofBitVec (callerKey field.toBitVec)) = encodeKey field.toNat 2 := by
  have shift := PBVarint.key_eq_shift field
  change (UInt64.ofNat (field.toNat * 8)).toBitVec = field.toBitVec <<< 3 at shift
  unfold callerKey
  rw [← shift]
  have word : (UInt64.ofNat (field.toNat * 8)).toBitVec + 2 =
      (UInt64.ofNat (field.toNat * 8 + 2)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_add_mod]
  rw [word, UInt64.ofBitVec_toBitVec]
  rfl

theorem wire_eq_varints (field length : UInt64) :
    wire field length = VarintPut.reference (key field) ++ VarintPut.reference length :=
  rfl

theorem caller_wire (field length : UInt64) :
    let result := (reference (key field) length).1
    ((result.take 24).drop 8).take (VarintPut.reference (key field)).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference length).length =
      wire field length := by
  rw [wire_eq_varints]
  exact MplexHeader.caller_wire (key field) length

/-- Appending the payload to this header gives the upstream length-delimited record. -/
theorem wire_matches_record (field : UInt64) (payload : ByteArray) :
    wire field (UInt64.ofNat payload.size) ++ payload.data.toList =
      encodeRecord ⟨field.toNat, .len payload⟩ := by
  simp [wire, encodeRecord, encodeValue, Value.wireType, List.append_assoc]

def WireClaim : Prop :=
  (∀ field : UInt64, VarintPut.reference (UInt64.ofBitVec (callerKey field.toBitVec)) =
    encodeKey field.toNat 2) ∧
  (∀ field length, let result := (reference (key field) length).1
    ((result.take 24).drop 8).take (VarintPut.reference (key field)).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference length).length = wire field length) ∧
  ∀ (field : UInt64) (payload : ByteArray),
    wire field (UInt64.ofNat payload.size) ++ payload.data.toList =
      encodeRecord ⟨field.toNat, .len payload⟩

theorem wire_claim : WireClaim := ⟨key_matches_caller, caller_wire, wire_matches_record⟩

example : wire 0 0 = [2, 0] := by decide +kernel
example : wire 15 127 = [122, 127] := by decide +kernel
example : wire 16 128 = [130, 1, 128, 1] := by decide +kernel
example : wire 536870911 300 = [250, 255, 255, 255, 15, 172, 2] := by decide +kernel
example : wire 2305843009213693952 0 = [2, 0] := by decide +kernel
example : wire 18446744073709551615 18446744073709551615 =
    [250, 255, 255, 255, 255, 255, 255, 255, 255, 1,
     255, 255, 255, 255, 255, 255, 255, 255, 255, 1] := by decide +kernel

end Libp2p.PBHead
