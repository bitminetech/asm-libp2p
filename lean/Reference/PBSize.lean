import EthLib.Networking.Encoding.Protobuf
import Reference.VarintLength

namespace Libp2p.PBSize

/-- The length-delimited protobuf key uses the upstream modulo-u64 key. -/
def key (field : UInt64) : UInt64 := UInt64.ofNat (field.toNat * 8 + 2)

/-- Mathematical byte count, before narrowing to the result word. -/
def size (field length : UInt64) : Nat :=
  (EthLib.Networking.Encoding.Protobuf.encodeKey field.toNat 2 ++
    EthLib.Networking.Encoding.Varint.encode length).length + length.toNat

theorem size_eq_varint_lengths (field length : UInt64) :
    size field length =
      VarintLength.reference (key field) + VarintLength.reference length + length.toNat := by
  simp [size, key, VarintLength.reference, EthLib.Networking.Encoding.Protobuf.encodeKey]

def result (field length : UInt64) : Option UInt64 :=
  if size field length < 2^64 then some (UInt64.ofNat (size field length)) else none

theorem size_matches_record (field : UInt64) (payload : ByteArray)
    (fits : payload.size < 2^64) :
    size field (UInt64.ofNat payload.size) =
      (EthLib.Networking.Encoding.Protobuf.encodeRecord ⟨field.toNat, .len payload⟩).length := by
  simp [size, EthLib.Networking.Encoding.Protobuf.encodeRecord,
    EthLib.Networking.Encoding.Protobuf.encodeValue,
    EthLib.Networking.Encoding.Protobuf.Value.wireType, Nat.mod_eq_of_lt fits, Nat.add_assoc]

/-- An unsigned addition reports whether the mathematical size crosses one word. -/
theorem add_overflow (length overhead : BitVec 64) :
    (length + overhead).toNat < length.toNat ↔ 2^64 ≤ length.toNat + overhead.toNat := by
  rw [BitVec.toNat_add]
  have hl := length.isLt
  have ho := overhead.isLt
  change length.toNat < 2^64 at hl
  change overhead.toNat < 2^64 at ho
  by_cases fits : length.toNat + overhead.toNat < 2^64
  · rw [Nat.mod_eq_of_lt fits]
    omega
  · have bound : (length.toNat + overhead.toNat - 2^64) < 2^64 := by omega
    have split : length.toNat + overhead.toNat =
        (length.toNat + overhead.toNat - 2^64) + 2^64 := by omega
    have reduced : (length.toNat + overhead.toNat) % 2^64 =
        length.toNat + overhead.toNat - 2^64 := by
      calc
        _ = ((length.toNat + overhead.toNat - 2^64) + 2^64) % 2^64 :=
          congrArg (fun n : Nat => n % 2^64) split
        _ = _ := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt bound]
    rw [reduced]
    omega

example : result 15 127 = some 129 := by decide +kernel
example : result 16 128 = some 132 := by decide +kernel
example : result 0 18446744073709551604 = some 18446744073709551615 := by decide +kernel
example : result 0 18446744073709551605 = none := by decide +kernel

end Libp2p.PBSize
