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
  have low : ∀ x : BitVec 8, x ||| 128 = (x &&& 127) ||| 128 := by
    decide +kernel
  simpa [BitVec.extractLsb'_or] using low (value.extractLsb' 0 8)

/-- A terminating value is exactly represented by the stored low byte. -/
theorem final_store (value : BitVec 64) (h : value < 128) :
    (value.extractLsb' 0 8).zeroExtend 64 = value := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero]
  have bound : value.toNat < 128 := h
  omega

/-- The continued machine byte agrees with EthLib's radix-128 byte formula. -/
theorem continued_store_ethlib (value : BitVec 64) :
    ((value ||| 128).truncate 8) = BitVec.ofNat 8 (value.toNat % 128 + 128) := by
  have low : ∀ x : BitVec 8, (x ||| 128).toNat = x.toNat % 128 + 128 := by
    decide +kernel
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_or]
  change (((value.setWidth 8) ||| (128 : BitVec 8)).toNat) = _
  rw [low]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The machine's seven-bit shift computes EthLib's next radix-128 value. -/
theorem shift_ethlib (value : BitVec 64) :
    (value >>> 7).toNat = value.toNat / 128 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Nine seven-bit shifts always leave a value below the terminal threshold. -/
theorem terminal_after_nine_shifts (value : BitVec 64) :
    (value >>> 63).toNat < 128 := by
  have bound := value.isLt
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

/-- Bounded byte recurrence using the machine operations. -/
def machineBytes : Nat → BitVec 64 → List (BitVec 8)
  | 0, _ => []
  | fuel + 1, value =>
      if value.toNat < 128 then [value.truncate 8]
      else ((value ||| 128).truncate 8) :: machineBytes fuel (value >>> 7)

/-- Each byte of the machine recurrence agrees with pinned EthLib, for every
    value and fuel budget. -/
theorem machineBytes_eq_encodeAux (fuel : Nat) (value : BitVec 64) :
    machineBytes fuel value =
      (EthLib.Networking.Encoding.Varint.encodeAux value.toNat fuel).map UInt8.toBitVec := by
  induction fuel generalizing value with
  | zero => rfl
  | succ fuel ih =>
    simp only [machineBytes, EthLib.Networking.Encoding.Varint.encodeAux,
      EthLib.Networking.Encoding.Varint.groupSize,
      EthLib.Networking.Encoding.Varint.payloadBits,
      EthLib.Networking.Encoding.Varint.continuation]
    split
    · rfl
    · simp only [List.map_cons]
      rw [continued_store_ethlib, ih, shift_ethlib]
      rfl

theorem machineBytes_eq_reference (value : UInt64) :
    machineBytes 10 value.toBitVec = (reference value).map UInt8.toBitVec := by
  simpa [reference, EthLib.Networking.Encoding.Varint.encode,
    EthLib.Networking.Encoding.Varint.maxLength] using machineBytes_eq_encodeAux 10 value.toBitVec

end Libp2p.VarintPut
