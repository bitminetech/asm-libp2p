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

theorem record_count_byte (value : UInt64) (i : Nat) (inside : i < 8) :
    ((record value)[i]?.getD 0).toBitVec =
      ((BitVec.ofNat 64 (VarintPut.reference value).length) >>> (8 * i)).setWidth 8 := by
  have bound := VarintPut.reference_length_le value
  simp only [record, List.append_assoc, EthLib.Base.ByteOrder.toLE, Vector.toList_ofFn]
  rw [List.getElem?_append_left (by simpa using inside), List.getElem?_ofFn, dif_pos inside,
    Option.getD_some]
  apply BitVec.eq_of_toNat_eq
  simp only [UInt8.toNat_toBitVec, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : (VarintPut.reference value).length < 2 ^ 64)]
  rfl

theorem record_payload_byte (value : UInt64) (i : Nat) (inside : i < 16) :
    ((record value)[8 + i]?.getD 0).toBitVec =
      ((VarintPut.reference value).map UInt8.toBitVec)[i]?.getD 0 := by
  have bound := VarintPut.reference_length_le value
  simp only [record, List.append_assoc]
  rw [List.getElem?_append_right (by simp), Vector.length_toList, Nat.add_sub_cancel_left,
    List.getElem?_map]
  by_cases present : i < (VarintPut.reference value).length
  · rw [List.getElem?_append_left present, List.getElem?_eq_getElem present]
    rfl
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate,
      List.getElem?_eq_none (by omega), if_pos (by omega)]
    rfl

/-- Compare all 48 observable bytes to the two fixed-size EthLib-backed records. -/
def Output (read : BitVec 64 → BitVec 8) (out : BitVec 64) (key length : UInt64) : Prop :=
  ∀ i < 48, read (out + BitVec.ofNat 64 i) = ((reference key length).1[i]?.getD 0).toBitVec

def RecordOutput (read : BitVec 64 → BitVec 8) (out : BitVec 64) (value : UInt64) : Prop :=
  let bytes := (VarintPut.reference value).map UInt8.toBitVec
  (∀ i < 8, read (out + BitVec.ofNat 64 i) =
    ((BitVec.ofNat 64 bytes.length) >>> (8 * i)).setWidth 8) ∧
  (∀ i < 16, read (out + 8#64 + BitVec.ofNat 64 i) = bytes[i]?.getD 0)

theorem RecordOutput.byte {read out value} (data : RecordOutput read out value)
    (i : Nat) (inside : i < 24) :
    read (out + BitVec.ofNat 64 i) = ((record value)[i]?.getD 0).toBitVec := by
  by_cases count : i < 8
  · rw [record_count_byte value i count]
    simpa only [List.length_map] using data.1 i count
  · have index : i = 8 + (i - 8) := by omega
    conv => lhs; rw [index]
    conv => rhs; rw [index]
    rw [record_payload_byte value (i - 8) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc]
    exact data.2 (i - 8) (by omega)

theorem Output.ofRecords {read out key length} (first : RecordOutput read out key)
    (second : RecordOutput read (out + 24#64) length) : Output read out key length := by
  intro i inside
  change _ = (((record key ++ record length)[i]?).getD 0).toBitVec
  by_cases head : i < 24
  · rw [List.getElem?_append_left (by rwa [record_length])]
    exact first.byte i head
  · rw [List.getElem?_append_right (by rw [record_length]; omega), record_length]
    conv => lhs; rw [show i = 24 + (i - 24) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact second.byte (i - 24) (by omega)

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

def WireClaim : Prop :=
  (∀ key length, let result := (reference key length).1
    ((result.take 24).drop 8).take (VarintPut.reference key).length ++
      ((result.drop 24).drop 8).take (VarintPut.reference length).length = wire key length) ∧
  ∀ frame : Frame, frame.Valid →
    wire (UInt64.ofNat (8 * frame.streamId + frame.flag.toNat)) (UInt64.ofNat frame.data.size) ++
      frame.data.data.toList = encode frame

theorem wire_claim : WireClaim := ⟨caller_wire, wire_matches_mplex⟩

end Libp2p.MplexHeader
