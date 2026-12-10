import EthLib.Networking.Libp2p.Mplex
import Proofs.VarintPut

namespace Libp2p.MplexHeader

open EthLib.Networking.Libp2p.Mplex

/-- The local helper emits the canonical protobuf varints for both raw u64s. -/
def wire (key length : UInt64) : List UInt8 :=
  VarintPut.reference key ++ VarintPut.reference length

/-- A writer record contains its byte count and sixteen payload bytes. -/
def record (value : UInt64) : List UInt8 :=
  (EthLib.Base.ByteOrder.toLE 8 (VarintPut.reference value).length).toList ++
    VarintPut.reference value ++ List.replicate (16 - (VarintPut.reference value).length) 0

def reference (key length : UInt64) : List UInt8 × UInt64 :=
  (record key ++ record length, 0)

theorem record_length (value : UInt64) : (record value).length = 24 := by
  have bound := VarintPut.reference_length_le value
  simp [record]
  omega

theorem wire_bound (key length : UInt64) : (wire key length).length ≤ 20 := by
  have k := VarintPut.reference_length_le key
  have n := VarintPut.reference_length_le length
  simp only [wire, List.length_append]
  omega

/-- The caller copies exactly the unpadded prefix starting after the count field. -/
theorem record_prefix (value : UInt64) :
    ((record value).drop 8).take (VarintPut.reference value).length =
      VarintPut.reference value := by
  simp [record]

theorem caller_wire (key length : UInt64) :
    let result := (reference key length).1
    ((result.take 24).drop 8).take (VarintPut.reference key).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference length).length =
      wire key length := by
  simp [reference, wire, ← record_length key,
    record_prefix]

example : wire 0 0 = [0, 0] := by decide +kernel
example : wire 8 127 = [8, 127] := by decide +kernel
example : wire 127 128 = [127, 128, 1] := by decide +kernel
example : wire 128 300 = [128, 1, 172, 2] := by decide +kernel
example : wire 300 1048576 = [172, 2, 128, 128, 64] := by decide +kernel
example : wire 9223372036854775806 0 =
    [254, 255, 255, 255, 255, 255, 255, 255, 127, 0] := by decide +kernel
example : wire 18446744073709551615 18446744073709551615 =
    [255, 255, 255, 255, 255, 255, 255, 255, 255, 1,
     255, 255, 255, 255, 255, 255, 255, 255, 255, 1] := by decide +kernel

theorem typed_key_bound (frame : Frame) (valid : frame.Valid) :
    8 * frame.streamId + frame.flag.toNat < 2 ^ 63 := by
  have id := valid.1
  have flag : frame.flag.toNat < 8 := by cases frame.flag <;> decide
  change frame.streamId < 2 ^ 60 at id
  omega

/-- Concatenating the two used prefixes and the payload gives the upstream
    frame encoding for every valid typed Mplex frame. -/
theorem wire_matches_mplex (frame : Frame) (valid : frame.Valid) :
    wire (UInt64.ofNat (8 * frame.streamId + frame.flag.toNat))
      (UInt64.ofNat frame.data.size) ++ frame.data.data.toList = encode frame := by
  have key := typed_key_bound frame valid
  have length : frame.data.size ≤ 1048576 := valid.2.1
  have keyNat : (UInt64.ofNat (8 * frame.streamId + frame.flag.toNat)).toNat =
      8 * frame.streamId + frame.flag.toNat := by
    change (8 * frame.streamId + frame.flag.toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have lenNat : (UInt64.ofNat frame.data.size).toNat = frame.data.size := by
    change frame.data.size % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  simp only [wire, VarintPut.reference_eq_uvarint, keyNat, lenNat, encode, List.append_assoc]

end Libp2p.MplexHeader
