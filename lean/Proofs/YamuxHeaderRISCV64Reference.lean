import Proofs.YamuxHeaderRISCV64RAM
import Proofs.YamuxHeaderReference

namespace Libp2p.YamuxHeader.RISCV64

/-- Bytes emitted by the shifts and stores, before any RAM assumptions. -/
def expectedBytes (kind flags streamId length : BitVec 64) : List (BitVec 8) :=
  [0, kind.truncate 8, (flags >>> 8).truncate 8, flags.truncate 8,
   (streamId >>> 24).truncate 8, (streamId >>> 16).truncate 8,
   (streamId >>> 8).truncate 8, streamId.truncate 8,
   (length >>> 24).truncate 8, (length >>> 16).truncate 8,
   (length >>> 8).truncate 8, length.truncate 8]

/-- The full 64-bit input domain agrees with the pinned EthLib adapter. -/
theorem expectedBytes_eq_reference (kind flags streamId length : BitVec 64) :
    expectedBytes kind flags streamId length =
      (fromWords (UInt64.ofBitVec kind) (UInt64.ofBitVec flags)
        (UInt64.ofBitVec streamId) (UInt64.ofBitVec length)).map UInt8.toBitVec := by
  unfold fromWords
  rw [header_bitvec]
  simp [expectedBytes, Bytes.encode, Bytes.byteAt_eq_extract, UInt64.toNat_ofBitVec,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, UInt8.ofNat,
    BitVec.truncate]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  all_goals omega

end Libp2p.YamuxHeader.RISCV64
